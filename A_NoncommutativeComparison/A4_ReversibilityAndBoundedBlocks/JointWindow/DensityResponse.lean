import ExpResponse
import ArcIntegral
import ArcFold

noncomputable section
namespace LieMemory
open MeasureTheory Matrix Filter NormedSpace
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem signed_density {D : ℝ → Space d} {B : ℝ} (hm : Measurable D) (hb : ∀ u, ‖D u‖ ≤ B) :
    ((Real.pi : ℂ)/2) • firstMode (signedData D) = ∫ u, rightDensity u • D u :=
  (signed_first hm hb).trans (rightArc_integral D)

theorem density_response (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B)
    {S : E → LineData d} (hs : ∀ y u, (S y).P u = exp (D y u)) :
    (∀ x, AnalyticAt ℝ (doubledField (lineField S)) x) ∧
      ∀ y, fderiv ℝ (doubledField (lineField S)) 0 y =
        ∫ u, rightDensity u • D y u := by
  obtain ⟨ha,hd⟩ := exp_line_response D hm hb hs
  exact ⟨ha,fun y => (hd y).trans (signed_density (hm y) (hb y).choose_spec)⟩

theorem density_family (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hh : ∀ x u, (D x u).IsHermitian)
    (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B) :
    ∃ S : E → LineData d, (∀ y u, (S y).P u = exp (D y u)) ∧
      (∀ x, AnalyticAt ℝ (doubledField (lineField S)) x) ∧
      ∀ y, fderiv ℝ (doubledField (lineField S)) 0 y = ∫ u, rightDensity u • D y u :=
  ⟨fun x => expLine (hm x) (hh x) (hb x).choose_spec, fun _ _ => rfl,
    density_response D hm hb (fun _ _ => rfl)⟩

end LieMemory
