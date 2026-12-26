import QuantumFlags.LabelBlocks

/-! A family of instruments indexed by an input label gives one channel.
Each Kraus operator reads that label and writes its own output label. -/
noncomputable section
namespace QuantumFlags
open Matrix
open scoped Kronecker

variable {I O J R : Type*} [DecidableEq J]

/-- The indices are the input label, the output label and the branch. -/
def taggedKraus (M : J → J → R → Matrix O I ℂ) (z : J × J × R) :
    Matrix (J × O) (I × J) ℂ :=
  Matrix.of fun y x =>
    if y.1 = z.2.1 then (if x.2 = z.1 then M z.1 z.2.1 z.2.2 y.2 x.1 else 0)
    else 0

variable [Fintype I] [Fintype O] [Fintype J] [Fintype R]

omit [Fintype I] in
theorem tagged_tp [DecidableEq I] (M : J → J → R → Matrix O I ℂ)
    (h : ∀ j, ∑ k, ∑ r, (M j k r)ᴴ * M j k r = 1) :
    ∑ z, (taggedKraus M z)ᴴ * taggedKraus M z = 1 := by
  ext ⟨x, j⟩ ⟨y, l⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro m _ hm
    simp [Matrix.mul_apply, taggedKraus, Ne.symm hm])]
  by_cases e : j = l
  · subst l
    have hj := congrArg (fun A : Matrix I I ℂ => A x y) (h j)
    simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, taggedKraus,
      Fintype.sum_prod_type, ite_mul, mul_ite] using hj
  · simp [Matrix.mul_apply, taggedKraus, e, Ne.symm e]

omit [Fintype O] [Fintype R] in
private theorem tagged_branch (M : J → J → R → Matrix O I ℂ)
    (X : Matrix I I ℂ) (a : J → ℝ) (j k : J) (r : R) (x y : O) :
    (taggedKraus M (j,k,r) * (X ⊗ₖ labelState a) * (taggedKraus M (j,k,r))ᴴ)
        (k,x) (k,y) =
      (a j : ℂ) * (M j k r * X * (M j k r)ᴴ) x y := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type,
    taggedKraus, labelState, Matrix.diagonal_apply, ite_mul, mul_ite]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

omit [Fintype O] in
theorem tagged_action (M : J → J → R → Matrix O I ℂ)
    (X : Matrix I I ℂ) (a : J → ℝ) (U : Matrix O O ℂ)
    (h : ∀ k, ∑ j, a j • (∑ r, M j k r * X * (M j k r)ᴴ) = a k • U) :
    (∑ z, taggedKraus M z * (X ⊗ₖ labelState a) * (taggedKraus M z)ᴴ) =
      labelState a ⊗ₖ U := by
  ext ⟨k, x⟩ ⟨l, y⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.kronecker_apply]
  rw [show (labelState a) k l = (if k = l then (a k : ℂ) else 0) from
    Matrix.diagonal_apply _ _ _]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k (Finset.mem_univ _) (by
    intro m _ hm
    simp [Matrix.mul_apply, taggedKraus, Ne.symm hm])]
  by_cases e : k = l
  · subst l
    have hk := congrArg (fun A : Matrix O O ℂ => A x y) (h k)
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum] at hk
    simp only [tagged_branch, ite_true, eq_self]
    exact hk
  · simp [Matrix.mul_apply, taggedKraus, e, Ne.symm e]

end QuantumFlags
