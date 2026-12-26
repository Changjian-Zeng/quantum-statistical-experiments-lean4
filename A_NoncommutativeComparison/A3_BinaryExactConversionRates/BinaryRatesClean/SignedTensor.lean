import RayBase

noncomputable section
namespace RayForms
open Matrix QCert
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 800000

variable {D F J : Type} [Fintype J] [DecidableEq F]

omit [DecidableEq F] in
theorem tensor_sum_right (T : Sq D) (E : J → Sq F) :
    (∑ i, T ⊗ₖ E i) = T ⊗ₖ (∑ i, E i) := by
  ext x y : 1
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

theorem signed_tensor (T B : Sq D) (E : J → Sq F) (σ t : J → ℝ)
    (ht : ∀ i, 0 < t i) (hs : (∑ i, σ i • E i) = 1) (x : ℝ) :
    (T + x • B) ⊗ₖ (1 : Sq F) =
      (∑ i, t i • ((T + (σ i * x / t i) • B) ⊗ₖ E i)) +
      T ⊗ₖ ((1 : Sq F) - ∑ i, t i • E i) := by
  have term (i : J) : t i • ((T + (σ i * x / t i) • B) ⊗ₖ E i) =
      T ⊗ₖ (t i • E i) + (x • B) ⊗ₖ (σ i • E i) := by
    rw [add_kronecker,smul_add,smul_kronecker,smul_smul,
      mul_div_cancel₀ _ (ht i).ne',kronecker_smul,kronecker_smul,smul_kronecker,smul_smul]
  simp only [term,Finset.sum_add_distrib,tensor_sum_right,hs]
  rw [add_kronecker,add_right_comm,← kronecker_add,add_sub_cancel]

theorem signed_remainder [Fintype F] {E : J → Sq F} {t b : J → ℝ} (ht : ∀ i, 0 < t i)
    (le : ∀ i, E i ≤ b i • (1 : Sq F)) (sum : (∑ i, t i * b i) ≤ 1) :
    ((1 : Sq F) - ∑ i, t i • E i).PosSemidef := by
  apply Matrix.le_iff.mp
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    fun i _ => smul_le_smul_of_nonneg_left (le i) (ht i).le) ?_
  simp only [smul_smul,← Finset.sum_smul]
  simpa only [one_smul] using
    smul_le_smul_of_nonneg_right sum (show (0 : Sq F) ≤ 1 from zero_le_one)

end RayForms
#print axioms RayForms.tensor_sum_right
#print axioms RayForms.signed_tensor
#print axioms RayForms.signed_remainder