import PerturbOrder

noncomputable section
namespace NearForms
open Matrix QCert RayForms
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 900000

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E]

theorem perturb_gram {U : Matrix E D ℂ} {x : D → ℂ} {F : Sq D} {a ε : ℝ}
    (hu : Uᴴ * U ≤ 1) (hx : star x ⬝ᵥ x = 1)
    (eq : (∑ i, ‖(U *ᵥ x) i‖ ^ 2) = a) (ha : 0 < a)
    (hf : (F - effect x)ᴴ * (F - effect x) ≤ ε ^ 2 • (1 : Sq D))
    (he : 0 ≤ ε) (he1 : ε ≤ 1) :
    let T := (1 / a) • ((U * F)ᴴ * (U * F))
    (-(3 * ε / a)) • (1 : Sq D) ≤ T - effect x ∧
      T - effect x ≤ (3 * ε / a) • (1 : Sq D) := by
  have h := perturb_difference ((perturb_contract hu (effect x)).trans (perturb_project hx))
    ((perturb_contract hu (F - effect x)).trans hf) he he1
  rw [Matrix.mul_sub, add_sub_cancel, perturb_contact, eq] at h
  have low := smul_le_smul_of_nonneg_left h.1 (inv_pos.mpr ha).le
  have high := smul_le_smul_of_nonneg_left h.2 (inv_pos.mpr ha).le
  rw [smul_sub, inv_smul_smul₀ ha.ne', smul_smul, mul_neg, ← div_eq_inv_mul] at low
  rw [smul_sub, inv_smul_smul₀ ha.ne', smul_smul, ← div_eq_inv_mul] at high
  simpa only [one_div] using And.intro low high

end NearForms

#print axioms NearForms.perturb_gram
