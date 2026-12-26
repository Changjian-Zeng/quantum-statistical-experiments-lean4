import SphereData
import RankMoment

noncomputable section
namespace CircleLimits
open Matrix QCert MeasureTheory Real
open scoped MatrixOrder ComplexOrder

theorem tilted_moment {D : Type} [Fintype D] [DecidableEq D]
    {μ : Measure (D → ℂ)} (s : SphereLaw μ) {G : Sq D} (h : G.PosDef)
    (y : ℝ) {m : ℕ} (p : 0 < m) {j : (Fin m → D) → ℂ} (v : symmetricWord D m j) :
    Integrable (ellipsoid (exp y • G⁻¹) m j) μ ∧
      component G m j = sizeAt D m * exp y ^ m * ∫ z, ellipsoid (exp y • G⁻¹) m j z ∂μ := by
  obtain ⟨hi, e⟩ := s.moment _ (h.inv.smul (exp_pos y)) m p j v
  have a : (exp y • G⁻¹)⁻¹ = (exp y)⁻¹ • G := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ (exp_pos y).ne',
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)]
  refine ⟨hi, ?_⟩
  rw [a, scale_component, inv_pow] at e
  rw [mul_comm (sizeAt D m), mul_assoc, ← e,
    mul_inv_cancel_left₀ (pow_ne_zero m (exp_pos y).ne')]

end CircleLimits

#print axioms CircleLimits.tilted_moment
