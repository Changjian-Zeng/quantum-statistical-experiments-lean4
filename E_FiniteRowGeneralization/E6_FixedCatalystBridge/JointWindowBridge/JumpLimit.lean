import WeightLimit
import JumpColumn

noncomputable section
namespace LieMemory
open Matrix MeasureTheory Filter
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal Topology
variable {d : ℕ}

theorem LineData.jump_ae_columns (R : LineData d) :
    ∀ᵐ t ∂circleLaw, boundaryColumns (jumpColumn (circleMultiplier_transpose d R.lpWeight)) t =
      ((R.forward t - (R.backward t)ᴴ)ᴴ)ᵀ :=
  R.pair.jump_columns (edge_weight R.hm R.ha R.hb R.lo R.up) R.weight_operator_ae

theorem LineData.jump_continuous (R : LineData d) :
    ContinuousAt (fun W => jumpColumn (circleMultiplier_transpose d W)) R.lpWeight := by
  have ha : AnalyticAt ℝ (circleMultiplier_transpose d) R.lpWeight :=
    ((circleMultiplier_transpose d).restrictScalars ℝ).analyticAt _
  have h := (normalized_path ha (edge_weight R.hm R.ha R.hb R.lo R.up)
    R.weight_operator_ae).1.continuousAt
  apply continuousAt_pi.mpr
  intro j
  exact ((circleMultiplier_transpose d).continuous.continuousAt.sub continuousAt_const).clm_apply
    (continuousAt_pi.mp h j)

theorem jumpColumn_tendsto (R : LineData d) {W : ℕ → Lp (Space d) ∞ circleLaw}
    (h : Tendsto W atTop (𝓝 R.lpWeight)) :
    Tendsto (fun n => jumpColumn (circleMultiplier_transpose d (W n))) atTop
      (𝓝 (jumpColumn (circleMultiplier_transpose d R.lpWeight))) :=
  R.jump_continuous.tendsto.comp h

end LieMemory
