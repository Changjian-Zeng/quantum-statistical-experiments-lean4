import FlagAngles
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace FlagPowers
open Matrix QuantumFlags FlagSlopes FlagCompletion FlagAngles
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1500000

variable {I O H J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] [Fintype R]

omit [DecidableEq O] in
theorem frame_extension (A : Matrix H I ℂ) (B : Matrix O I ℂ)
    (e : Aᴴ * A = Bᴴ * B) :
    ∃ (F : Matrix O H ℂ) (P : Matrix H H ℂ), Fᴴ * F + Pᴴ * P = 1 ∧ F * A = B ∧ P * A = 0 := by
  obtain ⟨C,h,p⟩ := QuantumCommon.orthogonalSection A
  let F := B * C
  let P := 1 - A * C
  have w : Fᴴ * F = A * C := by
    rw [show F = B * C from rfl,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,← e]
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using p
  have g : (A*C)ᴴ = A*C := by rw [← w,conjTranspose_mul,conjTranspose_conjTranspose]
  refine ⟨F,P,?_,?_,?_⟩
  · unfold P
    rw [w,conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,p,sub_self,sub_zero,g,add_sub_cancel]
  · let D := C * A - 1
    have z : A * D = 0 := by
      rw [show D = C * A - 1 from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,sub_self]
    have q : B * D = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul,Matrix.mul_assoc Dᴴ,← Matrix.mul_assoc Bᴴ,← e,Matrix.mul_assoc Aᴴ A,z]
      simp
    rw [show D = C * A - 1 from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at q
    exact q
  rw [show P = 1-A*C from rfl,Matrix.sub_mul,Matrix.one_mul,h,sub_self]

theorem joint_frame (A B : Matrix H I ℂ) (C D : Matrix O I ℂ)
    (l : Aᴴ * A = Cᴴ * C) (r : Bᴴ * B = Dᴴ * D) (m : Aᴴ * B = Cᴴ * D) (o : O) :
    ∃ K : Unit ⊕ H → Matrix O H ℂ, (∑ z, (K z)ᴴ * K z = 1) ∧
      applyFamily K (A * Aᴴ) = C * Cᴴ ∧ applyFamily K (B * Bᴴ) = D * Dᴴ := by
  have b : Bᴴ * A = Dᴴ * C := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose m
  have g : (fromCols A B)ᴴ * fromCols A B = (fromCols C D)ᴴ * fromCols C D := by
    simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul_fromCols,l,r,m,b]
  obtain ⟨F,P,tp,f,p⟩ := frame_extension _ _ g
  rw [mul_fromCols] at f p
  have a : F * A = C := Matrix.ext fun i j => congrArg (fun M => M i (.inl j)) f
  have d : F * B = D := Matrix.ext fun i j => congrArg (fun M => M i (.inr j)) f
  have u : P * A = 0 := Matrix.ext fun i j => congrArg (fun M => M i (.inl j)) p
  have v : P * B = 0 := Matrix.ext fun i j => congrArg (fun M => M i (.inr j)) p
  obtain ⟨K,t,h⟩ := complete_frames F P o tp
  refine ⟨K,t,?_,?_⟩
  · rw [h _ (by rw [← Matrix.mul_assoc,u,Matrix.zero_mul]),← a,conjTranspose_mul F A]
    simp only [Matrix.mul_assoc]
  rw [h _ (by rw [← Matrix.mul_assoc,v,Matrix.zero_mul]),← d,conjTranspose_mul F B]
  simp only [Matrix.mul_assoc]

def stack (M : J → R → Matrix O I ℂ) : Matrix (J × R × O) I ℂ :=
  Matrix.of fun z => M z.1 z.2.1 z.2.2

omit [DecidableEq O] [DecidableEq I] [Fintype I] [DecidableEq J] in
theorem stack_gram (M N : J → R → Matrix O I ℂ) :
    (stack M)ᴴ * stack N = ∑ j, ∑ r, (M j r)ᴴ * N j r := by
  ext i k
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply,stack,Matrix.of_apply,
    Fintype.sum_prod_type]

def take (K : H → Matrix (J × R × O) I ℂ) (j : J) (z : R × H) : Matrix O I ℂ :=
  (K z.2).submatrix (fun o => (j,z.1,o)) id

omit [Fintype I] [DecidableEq H] [DecidableEq O] [DecidableEq J] in
theorem take_tp (K : H → Matrix (J × R × O) I ℂ) (h : ∑ z, (K z)ᴴ * K z = 1) :
    ∑ j, ∑ z, (take K j z)ᴴ * take K j z = 1 := by
  rw [← h]
  ext i l
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.conjTranspose_apply,take,submatrix_apply,
    id_eq,Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset H))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq I] [DecidableEq H] [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J] in
theorem take_action {D : Type} [Fintype D] (K : H → Matrix (J × R × O) I ℂ) (Z : Matrix I I ℂ)
    (M : J → R → Matrix O D ℂ) (a : applyFamily K Z = stack M * (stack M)ᴴ)
    (j : J) : applyFamily (take K j) Z = ∑ r, M j r * (M j r)ᴴ := by
  ext i l
  simp only [applyFamily,Matrix.sum_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  have g := congrArg (fun A => A (j,r,i) (j,r,l)) a
  simpa only [applyFamily,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    take,submatrix_apply,id_eq,stack,Matrix.of_apply] using g

end FlagPowers
