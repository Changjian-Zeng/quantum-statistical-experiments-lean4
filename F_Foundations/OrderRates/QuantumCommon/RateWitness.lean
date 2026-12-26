import QuantumCommon.FiniteGap
import QuantumCommon.BestLimit

/-! The explicit noncommuting experiments have a common-channel rate
strictly below the two order-based infima. Both limits at the removable
orders and the operational limit are limits of the given functions. -/
namespace QuantumCommon
open Filter Topology QCert BlockDiagMemory
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem gap_best_tendsto :
    Tendsto (QRate.best (plainBlocks gapSource gapTarget)) atTop
      (𝓝 (sSup (blockSlopes (plainBlocks gapSource gapTarget)))) :=
  best_tendsto gap_stable ⟨massSlope, gap_upper⟩

theorem gap_rate_forms :
    sSup (eventualRates (plainBlocks gapSource gapTarget)) =
      sSup (blockSlopes (plainBlocks gapSource gapTarget)) ∧
    sSup (blockSlopes (plainBlocks gapSource gapTarget)) ≤ massSlope := by
  have hb : BddAbove (blockSlopes (plainBlocks gapSource gapTarget)) :=
    ⟨massSlope, gap_upper⟩
  exact ⟨eventual_sup_eq gap_stable hb, (block_sup_lub gap_stable hb).2 gap_upper⟩

/-- The same pair of experiments supplies every inequality and both
noncommutativity conditions. The optimizing quantum channel may vary
with the length but must act on both hypotheses simultaneously. -/
theorem gap_operational_witness :
    let X := gapSource
    let Y := gapTarget
    let F := plainBlocks X Y
    let R := sSup (blockSlopes F)
    (∀ i, IsFaithfulState (X i)) ∧ (∀ i, IsFaithfulState (Y i)) ∧
    X 0 * X 1 ≠ X 1 * X 0 ∧ Y 0 * Y 1 ≠ Y 1 * Y 0 ∧
    Tendsto rawRatio (𝓝[≠] 0) (𝓝 (orderRatio 0)) ∧
    Tendsto rawRatio (𝓝[≠] 1) (𝓝 (orderRatio 1)) ∧
    (∀ t : ℝ, 1 < orderRatio t) ∧
    (1 ≤ ⨅ t, orderRatio t) ∧
    1 ≤ sInf (rates34 (X 0) (X 1) (Y 0) (Y 1)) ∧
    Tendsto (QRate.best F) atTop (𝓝 R) ∧
    sSup (eventualRates F) = R ∧ R ≤ massSlope ∧ massSlope < 1 / 265 ∧
    (R < ⨅ t, orderRatio t) ∧
    R < sInf (rates34 (X 0) (X 1) (Y 0) (Y 1)) := by
  obtain ⟨a,b,c,d,hx,hy,h₀,h₁,horder,_,hsmall,hinf⟩ := dichotomy_witness
  have hr := (gap_rate_forms.2.trans_lt massSlope_strict).trans hsmall
  exact ⟨(binary_faithful_iff _ _).mpr ⟨a,b⟩, (binary_faithful_iff _ _).mpr ⟨c,d⟩,
    hx,hy,h₀,h₁,horder,hinf,value34,gap_best_tendsto,gap_rate_forms.1,
    gap_rate_forms.2,massSlope_strict,hr.trans_le hinf,hr.trans_le value34⟩

theorem gap_limsup_strict :
    limsup (QRate.best (plainBlocks gapSource gapTarget)) atTop <
      sInf (rates34 (gapSource 0) (gapSource 1) (gapTarget 0) (gapTarget 1)) := by
  rw [gap_best_tendsto.limsup_eq]
  exact (gap_rate_forms.2.trans_lt massSlope_strict).trans_le
    ((show (1:ℝ)/265 ≤ 1 by norm_num).trans value34)

end QuantumCommon

