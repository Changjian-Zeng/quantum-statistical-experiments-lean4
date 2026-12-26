import VectorTest

noncomputable section
namespace CircleLimits
open MeasureTheory Real

theorem integral_tilt {S : Type*} [MeasurableSpace S] {μ : Measure S} {f g : S → ℝ}
    {D K k y v : ℝ} {m : ℕ} (d : 0 < D) (q : 0 < K)
    (fi : Integrable f μ) (gi : Integrable g μ)
    (le : ∀ᵐ z ∂μ, f z ≤ K * g z)
    (e : v = D * exp y ^ m * ∫ z, f z ∂μ)
    (b : (∫ z, g z ∂μ) ≤ (exp k ^ m)⁻¹) :
    v ≤ (K * D) * exp (y - k) ^ m := by
  have bound := integral_mono_ae fi (gi.const_mul K) le
  rw [integral_const_mul] at bound
  calc
    v = D * exp y ^ m * ∫ z, f z ∂μ := e
    _ ≤ D * exp y ^ m * (K * (exp k ^ m)⁻¹) :=
      mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left b q.le))
        (mul_nonneg d.le (pow_nonneg (exp_pos y).le _))
    _ = _ := by rw [exp_sub, div_pow, div_eq_mul_inv]; ring

end CircleLimits
#print axioms CircleLimits.integral_tilt
