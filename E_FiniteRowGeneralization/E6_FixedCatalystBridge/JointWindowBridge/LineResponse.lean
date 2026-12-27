import ModeEval
import SolvePath
import Multiplier

noncomputable section
namespace LieMemory
open MeasureTheory Matrix Filter
open scoped ENNReal Matrix.Norms.L2Operator

variable {d : ℕ} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {S : D → LineData d} {x : D}
    {A : D → BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}

theorem LineData.weight (p : LineData d) :
    CircleWeight (circleData p.P) (min 1 (min p.a p.b⁻¹)) (max 1 (max p.b p.a⁻¹)) :=
  edge_weight p.hm p.ha p.hb p.lo p.up

def responseRead (d : ℕ) : (Fin d → BoundarySpace (Fiber d)) →L[ℝ] Space d :=
  ((-(Real.pi : ℂ)/2) • modeRead d).restrictScalars ℝ

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem line_read (S : D → LineData d)
    (hA : ∀ y v, ∀ᵐ t ∂circleLaw, A y v t = onFiber (circleData (S y).P t)ᵀ (v t)) :
    doubledField (lineField S) = fun y => responseRead d (normalizedColumn (A y)) := by
  funext y
  change (2:ℂ) • deriv (stripMatrix (S y).forward) 0 =
    (-(Real.pi : ℂ)/2) • modeRead d (normalizedColumn (A y))
  rw [(S y).pair.deriv_modeRead ((S y).pair.normalized_columns (S y).weight (hA y)),smul_smul]
  congr 1
  ring

theorem line_response_deriv
    {J : D →L[ℝ] (BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d))}
    (ha : HasFDerivAt A J x)
    (hA : ∀ y v, ∀ᵐ t ∂circleLaw, A y v t = onFiber (circleData (S y).P t)ᵀ (v t)) :
    HasFDerivAt (doubledField (lineField S)) ((responseRead d).comp
      (((normalizedVariation (A x)).restrictScalars ℝ).comp J)) x := by
  rw [line_read S hA]
  exact (responseRead d).hasFDerivAt.comp x
    (normalized_path_hasFDerivAt ha (S x).weight (hA x))

theorem line_response (ha : AnalyticAt ℝ A x)
    (hA : ∀ y v, ∀ᵐ t ∂circleLaw, A y v t = onFiber (circleData (S y).P t)ᵀ (v t)) :
    AnalyticAt ℝ (doubledField (lineField S)) x ∧
      ∀ v : D, fderiv ℝ (doubledField (lineField S)) x v =
        ((Real.pi : ℂ)/2) • modeRead d (fun j =>
          normalizedGreen (A x) ((fderiv ℝ A x v) (normalizedColumn (A x) j))) := by
  constructor
  · rw [line_read S hA]
    exact ((responseRead d).analyticAt _).comp (normalized_path ha (S x).weight (hA x)).1
  intro v
  rw [(line_response_deriv ha.differentiableAt.hasFDerivAt hA).fderiv]
  change (-(Real.pi : ℂ)/2) • modeRead d (normalizedVariation (A x) (fderiv ℝ A x v)) = _
  have he : normalizedVariation (A x) (fderiv ℝ A x v) = -(fun j =>
      normalizedGreen (A x) ((fderiv ℝ A x v) (normalizedColumn (A x) j))) :=
    funext fun j => normalized_variation_apply _ _ j
  rw [he, map_neg, neg_div, neg_smul, smul_neg, neg_neg]

theorem line_response_analytic {W : D → Lp (Space d) ∞ circleLaw}
    (ha : AnalyticAt ℝ W x)
    (hw : ∀ y, ∀ᵐ t ∂circleLaw, W y t = circleData (S y).P t) :
    AnalyticAt ℝ (doubledField (lineField S)) x := by
  have h := (((circleMultiplier_transpose d).restrictScalars ℝ).analyticAt _).comp ha
  refine (line_response (S := S) h ?_).1
  intro y v
  filter_upwards [circleMultiplier_transpose_ae (W y) v, hw y] with t ht he
  exact ht.trans (by rw [he])

theorem line_integrable [MeasurableSpace D] [BorelSpace D] {μ : Measure D}
    [IsFiniteMeasure μ] {K : Set D} (hk : IsCompact K) (hm : ∀ᵐ y ∂μ, y ∈ K)
    (ha : ∀ x ∈ K, AnalyticAt ℝ A x)
    (hA : ∀ y v, ∀ᵐ t ∂circleLaw, A y v t = onFiber (circleData (S y).P t)ᵀ (v t)) :
    Integrable (doubledField (lineField S)) μ := by
  have hc : ContinuousOn (doubledField (lineField S)) K := fun x hx =>
    (line_response (ha x hx) hA).1.continuousAt.continuousWithinAt
  have hi : IntegrableOn (doubledField (lineField S)) K μ := hc.integrableOn_compact hk
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

end LieMemory
