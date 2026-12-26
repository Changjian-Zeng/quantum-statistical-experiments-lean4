import QuantumCommon.SufficientWindow
import QuantumCommon.HarmonicGap

namespace QuantumCommon
open Filter QCert

/-- Existence and a strict upper bound use the exact same binary rows. -/
theorem strict_window :
    let F := plainBlocks gapSource gapTarget
    let R := sSup (blockSlopes F)
    (∃ r : ℝ, 0 < r ∧ EventuallyFloor F r) ∧
    Tendsto (QRate.best F) atTop (nhds R) ∧
    sSup (eventualRates F) = R ∧ 0 < R ∧ R < 1/532 ∧
    (∀ n m : ℕ, 0 < n → F n m → 532*m < n) ∧
    (1:ℝ) ≤ sInf (rates34 leftR leftS rightR rightS) ∧
    (1:ℝ) ≤ ⨅ t, orderRatio t ∧
    (∀ lam : ℝ, decay / 532 ≤ lam →
      limsup (QRate.best (imperfect (fun n => Real.exp (-lam*n)))) atTop < 1/532) := by
  have h : ∃ r : ℝ, 0 < r ∧ EventuallyFloor (plainBlocks gapSource gapTarget) r := concrete_floor
  refine ⟨h, gap_best_tendsto, gap_rate_forms.1, ?_, midpoint_strict_gap.2.1,
    midpoint_strict_gap.1, value34, order_lower, midpoint_strict_gap.2.2.2.2⟩
  obtain ⟨r, hr, hf⟩ := h
  exact hr.trans_le (eventual_le_block_bound
    (block_sup_lub gap_stable ⟨massSlope, gap_upper⟩).1 hf)

end QuantumCommon
