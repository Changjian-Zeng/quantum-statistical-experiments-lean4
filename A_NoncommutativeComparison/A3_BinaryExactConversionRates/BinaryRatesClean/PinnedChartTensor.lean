import PinnedChart

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open JointGrid (OpenPowers Packet blockChart)
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2100000

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem chart_tensor (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (hk : 2 ≤ k)
    (n : ℕ) :
    let _ := packetRing (nodes_open hk)
    tag (weight k) (chartPacket (blockChart u n) (fcBlock_state hz n) hk) =
      tag (weight k) (chartPacket u hz hk) ^ n := by
  intro inst
  rw [tag_tensor (nodes_open hk) (chartPacket u hz hk) n]
  apply tag_eq.mpr
  apply pair_move (nodes_open hk) (Equiv.refl (Fin n → u.F))
  rintro (_|i)
  · exact (base_tensor u n).symm
  · exact (weak_tensor hz u i.val n).symm

end PinnedRates
#print axioms PinnedRates.chart_tensor