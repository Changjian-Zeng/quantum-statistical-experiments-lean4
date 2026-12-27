import LineResponse
import ModeProduct
import ModeTest

noncomputable section
namespace LieMemory
open MeasureTheory Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {d : ℕ}

theorem StripPair.green_first {W G H Y : BoundaryCircle → Space d} {a b : ℝ}
    {A J : BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}
    (h : StripPair W G H a b) (hw : CircleWeight W a b)
    (hA : ∀ v, ∀ᵐ t ∂circleLaw, A v t = onFiber (W t)ᵀ (v t))
    (hJ : ∀ v, ∀ᵐ t ∂circleLaw, J v t = onFiber (Y t)ᵀ (v t)) :
    modeRead d (fun j => normalizedGreen A (J (normalizedColumn A j))) =
      firstMode (fun t => H t * Y t * (H t)ᴴ) := by
  let : CompleteSpace (strictModes (Fiber d)) := (strict_closed (Fiber d)).completeSpace_coe
  apply Matrix.ext
  intro i j
  let X := J (normalizedColumn A i)
  let Z := normalizedGreen A X
  have hm : Z ∈ strictModes (Fiber d) := toeplitz_green_mem _ A X
  change ⟪circleBase (Fiber d) (unitColumn j),boundaryShift (-1) Z⟫_ℂ = _
  rw [← h.strict_first hm j, ← h.testColumn_inner hw hA j Z, ← h.testColumn_mode hw hA hJ i j]
  exact toeplitz_green_eq _ A hw.positive (normalized_path_lower hw hA) X
    (testColumn A j) (testColumn_mem hw hA j)

theorem weighted_response {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E → LineData d} {Y : BoundaryCircle → Space d}
    {A : E → BoundarySpace (Fiber d) →L[ℂ] BoundarySpace (Fiber d)}
    {x y : E} (ha : AnalyticAt ℝ A x)
    (hA : ∀ z v, ∀ᵐ t ∂circleLaw, A z v t = onFiber (circleData (S z).P t)ᵀ (v t))
    (hJ : ∀ v, ∀ᵐ t ∂circleLaw, fderiv ℝ A x y v t = onFiber (Y t)ᵀ (v t)) :
    fderiv ℝ (doubledField (lineField S)) x y =
      ((Real.pi : ℂ)/2) • firstMode (fun t =>
        (S x).backward t * Y t * ((S x).backward t)ᴴ) := by
  rw [(line_response ha hA).2 y, (S x).pair.green_first (S x).weight (hA x) hJ]

end LieMemory
