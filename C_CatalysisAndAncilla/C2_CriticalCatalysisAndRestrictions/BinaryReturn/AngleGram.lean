import FlagConstant
import QuantumCommon.Section

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1450000

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J]

theorem complete_frames (F : Matrix O I ℂ) (P : Matrix I I ℂ)
    (o : O) (h : Fᴴ * F + Pᴴ * P = 1) :
    ∃ K : Unit ⊕ I → Matrix O I ℂ, (∑ r, (K r)ᴴ * K r = 1) ∧
      ∀ M : Matrix I I ℂ, P * M = 0 → applyFamily K M = F * M * Fᴴ := by
  let A := fun i : I => Matrix.of fun x : O => fun k : I =>
    if x = o then (if k = i then (1 : ℂ) else 0) else 0
  have tp : ∑ i, (A i)ᴴ * A i = 1 := by
    ext k m
    simp [Matrix.sum_apply,Matrix.mul_apply,A,Matrix.one_apply,apply_ite star,mul_ite,eq_comm]
  let K := Sum.elim (fun _ : Unit => F) (fun i => A i * P)
  refine ⟨K,?_,?_⟩
  · have b : ∑ i, (A i * P)ᴴ * (A i * P) = Pᴴ * P := by
      calc
        _ = Pᴴ * (∑ i, (A i)ᴴ * A i) * P := by
          simp only [conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
        _ = _ := by rw [tp,Matrix.mul_one]
    simp only [K,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,b,h]
  intro M z
  have s (i : I) : A i * P * M = 0 := by rw [Matrix.mul_assoc,z,Matrix.mul_zero]
  simp [applyFamily,K,Fintype.sum_sum_type,s]

theorem gram_channel (A : Matrix I J ℂ) (B : Matrix O J ℂ)
    (e : Aᴴ * A = Bᴴ * B) (o : O) (X Y : Matrix J J ℂ) :
    CommonChannel (A * X * Aᴴ) (A * Y * Aᴴ) (B * X * Bᴴ) (B * Y * Bᴴ) := by
  obtain ⟨C,h,p⟩ := QuantumCommon.orthogonalSection A
  let F := B * C
  let P := 1 - A * C
  have w : Fᴴ * F = A * C := by
    rw [show F = B * C from rfl,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ,← e]
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using p
  have g : (A*C)ᴴ = A*C := by rw [← w,conjTranspose_mul,conjTranspose_conjTranspose]
  have a : Fᴴ * F + Pᴴ * P = 1 := by
    unfold P
    rw [w,conjTranspose_sub,conjTranspose_one,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,p,sub_self,sub_zero,g,add_sub_cancel]
  have f : F * A = B := by
    let D := C * A - 1
    have z : A * D = 0 := by
      rw [show D = C * A - 1 from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h,sub_self]
    have q : B * D = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul,Matrix.mul_assoc Dᴴ,← Matrix.mul_assoc Bᴴ,← e,Matrix.mul_assoc Aᴴ A,z]
      simp
    rw [show D = C * A - 1 from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at q
    exact q
  have r : P * A = 0 := by rw [show P = 1-A*C from rfl,Matrix.sub_mul,Matrix.one_mul,h,sub_self]
  obtain ⟨K,tp,v⟩ := complete_frames F P o a
  have act (Z : Matrix J J ℂ) : applyFamily K (A * Z * Aᴴ) = B * Z * Bᴴ := by
    rw [v _ (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r]; simp),← f,conjTranspose_mul F A]
    simp only [Matrix.mul_assoc]
  exact ⟨Unit ⊕ I,inferInstance,K,tp,act X,act Y⟩

end FlagAngles
