import WeightedResponse
import DisjointExp
import ExpResponse
import ArcTrace
import OddField

noncomputable section
namespace LieMemory
open MeasureTheory Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {d : ℕ}

theorem odd_field_edge (S : LineData d) (Y : ℝ → Space d) (u : ℝ) :
    oddField S Y ((arcInverse u : ℝ) : BoundaryCircle) =
      edgeBackward S u * Y u * (edgeBackward S u)ᴴ := by
  unfold oddField signedData edgeBackward
  rw [ite_eq_left (arc_character_pos (arcInverse_mem u))]
  exact congrArg (fun v => edgeBackward S u * Y v * (edgeBackward S u)ᴴ) (rightArc_inverse u)

theorem off_support_response {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B)
    {S : E → LineData d} (hs : ∀ z u, (S z).P u = exp (D z u))
    (x y : E) (h : ∀ u, D y u = 0 ∨ D x u = 0) :
    let F (u : ℝ) := rightDensity u •
      (edgeBackward (S x) u * D y u * (edgeBackward (S x) u)ᴴ)
    Integrable F ∧ fderiv ℝ (doubledField (lineField S)) x y = ∫ u, F u := by
  obtain ⟨A,hA⟩ := log_multiplier D hm hb
  have ha : AnalyticAt ℝ (fun z => exp (A z)) x :=
    (exp_analytic (𝕂 := ℝ) _).comp (A.analyticAt x)
  have h₁ (z : E) (v : BoundarySpace (Fiber d)) :
      ∀ᵐ t ∂circleLaw, exp (A z) v t = onFiber (circleData (S z).P t)ᵀ (v t) := by
    filter_upwards [operator_exp_transpose_ae (hA z) v] with t ht
    rw [show (S z).P = (fun u => exp (D z u)) from funext (hs z), circleData_exp,ht]
  have h₂ (v : BoundarySpace (Fiber d)) :
      ∀ᵐ t ∂circleLaw, fderiv ℝ (fun z => exp (A z)) x y v t =
        onFiber (signedData (D y) t)ᵀ (v t) := by
    rw [disjoint_exp_deriv A x y (hA x) (hA y) h]
    exact hA y v
  have hi := oddField_integrable (S x) (hm y) (hb y).choose_spec
  have ho := oddField_mirror (S x) (Y := D y) fun u =>
    (h u).imp_right fun he => by rw [hs,he,exp_zero]
  have he := odd_first hi ho
  have hf := odd_integrable hi
  simp_rw [odd_field_edge] at he hf
  exact ⟨hf,(weighted_response ha h₁ h₂).trans he⟩

end LieMemory
