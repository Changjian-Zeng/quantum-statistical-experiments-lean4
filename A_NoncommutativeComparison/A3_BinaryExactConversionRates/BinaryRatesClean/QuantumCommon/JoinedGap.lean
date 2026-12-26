import QuantumCommon.StrictWindow
import QuantumCommon.SupportLimit
import QuantumCommon.OverlapSharp
import QuantumCommon.Galke
import QuantumCommon.ChoiSDP

namespace QuantumCommon
open Filter QCert
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- All rates and comparison quantities below refer to the same two
experiments. No uniform dimension or mass bound across blocks is imposed. -/
theorem joint_rate_window :
    let F := plainBlocks gapSource gapTarget
    let G := sharedBlocks gapSource gapTarget
    let R := sSup (blockSlopes F)
    let S := sSup (blockSlopes G)
    Tendsto (QRate.best F) atTop (nhds R) ∧
    Tendsto (QRate.best G) atTop (nhds S) ∧
    sSup (eventualRates F) = R ∧ sSup (eventualRates G) = S ∧
    0 < R ∧ R ≤ S ∧ S < 1/532 ∧
    (∀ n m : ℕ, 0 < n → G n m → 532*m < n) ∧
    (1:ℝ) ≤ sInf (rates34 leftR leftS rightR rightS) ∧
    (1:ℝ) ≤ ⨅ t, orderRatio t ∧
    (∀ lam : ℝ, decay / 532 ≤ lam →
      limsup (QRate.best (imperfect (fun n => Real.exp (-lam*n)))) atTop < 1/532) := by
  obtain ⟨_,tf,hf,hp,_,_,ha,hb,he⟩ := strict_window
  obtain ⟨tg,hg,hle,_,hlt⟩ := shared_gap_limit
  exact ⟨tf,tg,hf,hg,hp,hle,hlt,shared_strict_gap.2.1,ha,hb,he⟩

end QuantumCommon
