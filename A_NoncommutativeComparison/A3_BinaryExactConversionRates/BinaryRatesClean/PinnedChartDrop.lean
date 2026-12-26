import PinnedChart
import ChartTrace

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open JointGrid (OpenPowers Packet blockChart)
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2100000

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem chart_drop (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (sub : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin) (hk : 2 ≤ k) :
    Pins (weight k) (chartPacket u hz hk) (Packet.one (Option (Nodes k))) := by
  obtain ⟨Φ,p⟩ := JointGrid.chart_to_unit u hz hk
  refine ⟨Φ,?_,fun i => p (1,i)⟩
  change Φ.apply (baseState u) = (1:Sq Unit)
  have h := Φ.apply_trace (baseState u)
  have h' := h.trans (base_state hz sub u).2
  ext ⟨⟩ ⟨⟩ : 1
  rw [Matrix.one_apply_eq]
  change (Φ.apply (baseState u) : Sq Unit).trace = 1 at h'
  let _ : Unique (Packet.one (JointGrid.Slots k)).D := inferInstanceAs (Unique Unit)
  rw [Matrix.trace,Fintype.sum_unique] at h'
  exact h'

end PinnedRates
#print axioms PinnedRates.chart_drop