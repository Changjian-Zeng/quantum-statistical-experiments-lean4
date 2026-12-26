import AxisDensity
import GramIntegral

noncomputable section

namespace SphereMoments

open Matrix QCert CongruentForms CircleLimits RayForms MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D] {x : D → ℂ}

theorem weighted_value (u : star x ⬝ᵥ x = 1) (m : ℕ) (t : ℝ)
    (w : ↥(typeSet D m) → ℂ) {B : (D → ℂ) → ℝ}
    (i : Integrable (fun z => weightZero B x m t z • powerGram m z) (directions D)) :
    Integrable (valueAt B m (symColumn D m *ᵥ w) (axial x t)) (directions D) ∧
      (∫ z, valueAt B m (symColumn D m *ᵥ w) (axial x t) z ∂directions D) =
        Real.exp (((Fintype.card D : ℝ) - 1) * t) * quad (gramAt B x m t) w := by
  obtain ⟨hi, he⟩ := gram_integral i w
  have eq : valueAt B m (symColumn D m *ᵥ w) (axial x t) =ᵐ[directions D]
      (fun z => Real.exp (((Fintype.card D : ℝ) - 1) * t) *
        (weightZero B x m t z * ‖star w ⬝ᵥ pureCoord m z‖ ^ 2)) :=
    (directions_unit D).mono fun _ v => value_identity u v B m t w
  refine ⟨(hi.const_mul _).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_const_mul, gramAt, he]

end SphereMoments

#print axioms SphereMoments.weighted_value
