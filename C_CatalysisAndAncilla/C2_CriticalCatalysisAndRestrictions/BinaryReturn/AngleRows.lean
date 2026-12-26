import AngleRegister

noncomputable section
namespace FlagAngles
open Matrix QuantumFlags FlagSlopes FlagCompletion
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1750000

variable {I O J R : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [DecidableEq J] [Fintype R] {X Y : Matrix I I ℂ} {U V : Matrix O O ℂ}

def ray (u : Bool → ℂ) := vecMulVec u (star u)

theorem marked_entry (a : J → ℝ) (u : J → Bool → ℂ) (j k : J) (i l : Bool) :
    marked a u (j,i) (k,l) = if j = k then (a j : ℂ) * ray (u j) i l else 0 := by
  simp only [marked,rayState,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    vecMulVec_apply,Pi.star_apply,slot]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro w _ ne; simp [ne.symm])]
  by_cases e : j = k <;> simp [e,Ne.symm,ray,vecMulVec_apply]

variable (K : R → Matrix ((J × Bool) × O) (I × J × Bool) ℂ)

def block (j k : J) (r : R) : Matrix (Bool × O) (I × Bool) ℂ :=
  (K r).submatrix (fun z => ((k,z.1),z.2)) (fun z => (z.1,j,z.2))

omit [Fintype I] [DecidableEq O] in
theorem block_tp (tp : ∑ r, (K r)ᴴ * K r = 1) (j : J) :
    ∑ k, ∑ r, (block K j k r)ᴴ * block K j k r = 1 := by
  ext ⟨i,x⟩ ⟨l,y⟩
  have h := congrArg (fun M => M (i,j,x) (l,j,y)) tp
  rw [Finset.sum_comm]
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,block,
    Matrix.submatrix_apply,Fintype.sum_prod_type,Matrix.one_apply,Prod.mk.injEq,true_and] using h

omit [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem block_action (a : J → ℝ) (u : J → Bool → ℂ)
    (e : applyFamily K (X ⊗ₖ marked a u) = marked a u ⊗ₖ U) (k : J) :
    ∑ j, a j • applyFamily (block K j k) (X ⊗ₖ ray (u j)) =
      a k • (ray (u k) ⊗ₖ U) := by
  ext ⟨x,i⟩ ⟨y,l⟩
  have h := congrArg (fun M => M ((k,x),i) ((k,y),l)) e
  simp only [applyFamily,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Fintype.sum_prod_type,marked_entry,ite_true,mul_ite,mul_zero] at h
  simp only [applyFamily,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum,
    block,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,
    Fintype.sum_prod_type,Matrix.kronecker_apply]
  rw [Finset.sum_comm]
  rw [← mul_assoc,← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  conv_rhs => rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro m _ e; simp [e])]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem ray_trace {u : Bool → ℂ} (h : rayInner u u = 1) : (ray u).trace = 1 := by
  rw [ray,trace_vecMulVec,dotProduct_comm]
  exact h

end FlagAngles
