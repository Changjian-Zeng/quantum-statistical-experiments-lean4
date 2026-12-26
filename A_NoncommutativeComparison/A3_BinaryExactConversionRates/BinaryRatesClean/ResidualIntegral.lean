import ResidualData

noncomputable section
namespace SphereMoments
open Matrix QCert CongruentForms RayForms CircleLimits MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D] [DecidableEq D] {x : D → ℂ}

theorem residual_pointwise (B : (D → ℂ) → ℝ) (u : star x ⬝ᵥ x = 1)
    (t : ℝ) (m : ℕ) (v w : ↥(typeSet D m) → ℂ) {z : D → ℂ} (hz : star z ⬝ᵥ z = 1) :
    residual B x t m (symColumn D m *ᵥ v) (symColumn D m *ᵥ w) z * density (axial x t) z =
      Real.exp (((Fintype.card D : ℝ) - 1) * t) *
        (weightZero B x m t z * ‖star w ⬝ᵥ pureCoord m z‖^2 -
          2 * (weightOne B x m t z * (star w ⬝ᵥ (powerGram m z *ᵥ v)).re) +
          weightTwo B x m t z * ‖star v ⬝ᵥ pureCoord m z‖^2) := by
  rw [residual, ← mul_div_assoc, ← sub_div, residual_form, axis_density u hz,
    weightOne, weightTwo, weightZero]
  ring

theorem residual_integral [Nonempty D] {B : (D → ℂ) → ℝ}
    (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (t : ℝ) (m : ℕ) (v w : ↥(typeSet D m) → ℂ) :
    (∫ z, residual B x t m (symColumn D m *ᵥ v) (symColumn D m *ᵥ w) z *
      density (axial x t) z ∂directions D) =
      Real.exp (((Fintype.card D : ℝ) - 1) * t) *
        (quad (gramAt B x m t) w - 2 * (star w ⬝ᵥ (gramOne B x m t *ᵥ v)).re +
          quad (gramTwo B x m t) v) := by
  obtain ⟨i₀, e₀⟩ := gram_integral (weight_int b p u m t) w
  obtain ⟨i₁, e₁⟩ := mixed_integral (kernel_int m t
    (fun z hz => weight_one_cont b u m t z hz (p z hz))) v w
  obtain ⟨i₂, e₂⟩ := gram_integral (kernel_int m t
    (fun z hz => weight_two_cont b u m t z hz (p z hz))) v
  rw [gramAt, gramOne, gramTwo, e₀, e₁, e₂, ← integral_const_mul (2 : ℝ),
    ← integral_sub i₀ (i₁.const_mul 2), ← integral_add (i₀.sub' (i₁.const_mul 2)) i₂,
    ← integral_const_mul]
  exact integral_congr_ae ((directions_unit D).mono fun _ hz => residual_pointwise B u t m v w hz)

end SphereMoments

#print axioms SphereMoments.residual_pointwise
#print axioms SphereMoments.residual_integral
