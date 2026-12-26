import QuantumCommon.ArcTaylorCut
import QuantumCommon.ArcRootWordRecovery

/-! Exact two-way conversion from tests of bounded word length. -/
namespace QuantumCommon
open Matrix QCert
variable {I J τ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {X : τ → Sq I} {Y : τ → Sq J} {u : τ}

theorem arcTaylorCut_recovery (hx : ∀ i, State (X i)) (hy : ∀ i, State (Y i))
    (he : ∀ l : List (τ × ℤ), l.length ≤ Fintype.card I ^ 2 + Fintype.card J ^ 2 →
      arcRootShifted X u l = arcRootShifted Y u l) : Exact X Y ∧ Exact Y X :=
  arcRootShifted_recovery hx hy (arcTaylorCut_shifted he)

end QuantumCommon
