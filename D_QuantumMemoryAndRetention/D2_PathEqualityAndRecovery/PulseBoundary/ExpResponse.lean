import ModeProjection
import LineResponse
import ExpLine
import OperatorExp
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace LieMemory
open MeasureTheory Matrix Filter NormedSpace
open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exp_operator_response {S : E → LineData d} {W : E → BoundaryCircle → Space d}
    {A : E →L[ℝ] (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))}
    (hs : ∀ y t, circleData (S y).P t = exp (W y t))
    (hA : ∀ y v, ∀ᵐ t ∂circleLaw, A y v t = onFiber (W y t)ᵀ (v t)) :
    (∀ x, AnalyticAt ℝ (doubledField (lineField S)) x) ∧
      ∀ y, fderiv ℝ (doubledField (lineField S)) 0 y =
        ((Real.pi : ℂ)/2) • firstMode (W y) := by
  have ha (x : E) : AnalyticAt ℝ (fun y => exp (A y)) x :=
    (exp_analytic (𝕂 := ℝ) _).comp (A.analyticAt x)
  have hA' (y : E) (v : BoundarySpace (Fiber d)) :
      ∀ᵐ t ∂circleLaw, exp (A y) v t = onFiber (circleData (S y).P t)ᵀ (v t) := by
    filter_upwards [operator_exp_transpose_ae (hA y) v] with t ht
    rw [hs,ht]
  refine ⟨fun x => (line_response (ha x) hA').1,fun y => ?_⟩
  have he : HasFDerivAt (fun u => exp (A u)) A 0 := by
    have hz : HasFDerivAt exp
        (1 : (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)) →L[ℝ]
          (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))) (A 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    exact hz.comp 0 A.hasFDerivAt
  rw [(line_response (ha 0) hA').2 y, he.fderiv, map_zero, exp_zero]
  exact congrArg (fun M : Space d => ((Real.pi : ℂ)/2) • M)
    (modeRead_green_multiplier (hA y))

variable [FiniteDimensional ℝ E]

theorem log_multiplier (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B) :
    ∃ A : E →L[ℝ] (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)),
      ∀ y v, ∀ᵐ t ∂circleLaw, A y v t = onFiber (signedData (D y) t)ᵀ (v t) := by
  have h (x) := signedData_memLp (hm x) (hb x).choose_spec
  let L (x) := (h x).toLp (signedData (D x))
  have hl (x) : ∀ᵐ t ∂circleLaw, L x t = signedData (D x) t := (h x).coeFn_toLp
  let J : E →ₗ[ℝ] Lp (Space d) ∞ circleLaw :=
    { toFun := L
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [hl (x+y),hl x,hl y,Lp.coeFn_add (L x) (L y)] with t ht hx hy ha
        rw [ht,ha,Pi.add_apply,hx,hy,map_add]
        unfold signedData
        split
        · rfl
        · split
          · simp [add_comm]
          · simp
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [hl (c • x),Lp.coeFn_smul c (L x),hl x] with t ht hc hx
        rw [ht, RingHom.id_apply,hc,Pi.smul_apply,hx,map_smul]
        exact signedData_smul c (D x) t }
  refine ⟨((circleMultiplier_transpose d).restrictScalars ℝ).comp J.toContinuousLinearMap,
    fun y v => ?_⟩
  filter_upwards [circleMultiplier_transpose_ae (L y) v, hl y] with t ht he
  exact ht.trans (by rw [he])

theorem exp_line_response (D : E →ₗ[ℝ] (ℝ → Space d))
    (hm : ∀ x, Measurable (D x)) (hb : ∀ x, ∃ B : ℝ, ∀ u, ‖D x u‖ ≤ B)
    {S : E → LineData d} (hs : ∀ y u, (S y).P u = exp (D y u)) :
    (∀ x, AnalyticAt ℝ (doubledField (lineField S)) x) ∧
      ∀ y, fderiv ℝ (doubledField (lineField S)) 0 y =
        ((Real.pi : ℂ)/2) • firstMode (signedData (D y)) := by
  obtain ⟨A,hA⟩ := log_multiplier D hm hb
  apply exp_operator_response _ hA
  intro y t
  rw [show (S y).P = (fun u => exp (D y u)) from funext (hs y), circleData_exp]

end LieMemory
