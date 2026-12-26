import SignedWeights
import RayContact

noncomputable section
namespace RayForms
open Matrix QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {J E F : Type} [Fintype J] [Fintype E] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem branch_dot (U : Matrix E F ℂ) (v : F → ℂ) :
    star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) = ((∑ k, ‖(U *ᵥ v) k‖^2 : ℝ) : ℂ) := by
  rw [← contact_dot,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]

theorem branch_norm (U : Matrix E F ℂ) {b : ℝ} (le : Uᴴ * U ≤ b • (1 : Sq F))
    {v : F → ℂ} (hv : (∑ k, ‖v k‖^2) = 1) : (∑ k, ‖(U *ᵥ v) k‖^2) ≤ b := by
  have h := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp le).dotProduct_mulVec_nonneg v)).1
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,branch_dot,
    contact_dot,hv,Complex.sub_re,Complex.smul_re,Complex.ofReal_re,Complex.ofReal_re,
    smul_eq_mul,mul_one] at h
  exact sub_nonneg.mp h

theorem signed_branch (U : J → Matrix E F ℂ) {σ p : J → ℝ} {r : ℝ}
    (hs : ∀ i, σ i ≤ 1) (sum : (∑ i, σ i • ((U i)ᴴ * U i)) = 1)
    {v : F → ℂ} (hv : (∑ k, ‖v k‖^2) = 1)
    (hr : 0 < r) (lt : ∑ i, p i < r) :
    ∃ i, p i < r * (∑ k, ‖(U i *ᵥ v) k‖^2) := by
  let w := fun i => ∑ k, ‖(U i *ᵥ v) k‖^2
  have eq : (∑ i, σ i * w i) = 1 := by
    have h := congrArg (fun M : Sq F => (star v ⬝ᵥ (M *ᵥ v)).re) sum
    simp only [Matrix.sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,
      branch_dot,one_mulVec,contact_dot,hv,Complex.re_sum,Complex.smul_re,
      Complex.ofReal_re,smul_eq_mul] at h
    exact h
  by_contra! neg
  apply lt.not_ge
  calc
    r = r * (∑ i, σ i * w i) := by rw [eq,mul_one]
    _ ≤ ∑ i, p i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => le_trans (mul_le_mul_of_nonneg_left ?_ hr.le) (neg i)
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun k _ => sq_nonneg _) (hs i)

end RayForms
#print axioms RayForms.branch_dot
#print axioms RayForms.branch_norm
#print axioms RayForms.signed_branch