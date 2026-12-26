import ExpResponse
import ModeEval

noncomputable section
namespace LieMemory
open MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

theorem analytic_columns {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B)
    {S : E → LineData d} (hs : ∀ y u, (S y).P u = exp (D y u)) :
    ∃ f : E → Fin d → BoundarySpace (Fiber d), (∀ y, AnalyticAt ℝ f y) ∧
      ∀ y, ∀ᵐ t ∂circleLaw, boundaryColumns (f y) t = ((S y).backward t)ᵀ := by
  obtain ⟨A, hA⟩ := log_multiplier D hm hb
  have hW (y : E) (v : BoundarySpace (Fiber d)) :
      ∀ᵐ t ∂circleLaw, exp (A y) v t = onFiber (circleData (S y).P t)ᵀ (v t) := by
    filter_upwards [operator_exp_transpose_ae (hA y) v] with t ht
    rw [show (S y).P = (fun u => exp (D y u)) from funext (hs y), circleData_exp, ht]
  have ha (y : E) : AnalyticAt ℝ (fun x => exp (A x)) y :=
    (exp_analytic (𝕂 := ℝ) _).comp (A.analyticAt y)
  exact ⟨fun y => normalizedColumn (exp (A y)),
    fun y => (normalized_path (ha y) (S y).weight (hW y)).1,
    fun y => (S y).pair.normalized_columns (S y).weight (hW y)⟩

end LieMemory
