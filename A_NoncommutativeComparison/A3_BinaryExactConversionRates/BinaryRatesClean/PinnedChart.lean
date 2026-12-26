import BaseTensor
import ChartTensor
import PinnedBoundTensor
import PinnedRingMass

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open JointGrid (OpenPowers Packet blockChart)
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2100000

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

abbrev Nodes (k : ℕ) := {s : ℝ // SignedNode (1/k) s}

def weight (k : ℕ) (i : Nodes k) : ℝ := i.val

theorem nodes_finite (hk : 2 ≤ k) : Finite (Nodes k) := by
  let _ := JointGrid.slots_finite hk
  exact Finite.of_injective (fun i : Nodes k => ((1,i) : JointGrid.Slots k))
    (fun _ _ eq => congrArg Prod.snd eq)

theorem nodes_open (hk : 2 ≤ k) : OpenPowers (weight k) :=
  fun i => JointGrid.slots_open hk (1,i)

theorem nodes_positive (hk : 2 ≤ k) : ∃ i : Nodes k, 0 < weight k i := by
  obtain ⟨i,h⟩ := JointGrid.slots_positive hk
  exact ⟨i.2,h⟩

def chartPacket (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (hk : 2 ≤ k) :
    Packet (Option (Nodes k)) where
  D := u.F
  val i := match i with
    | none => baseState u
    | some j => CFC.sqrt (u.form 1 j.val)
  hp i := by
    cases i with
    | none => exact base_definite hz u
    | some j => exact (JointGrid.chartPacket u hz hk).hp (1,j)

theorem chart_none (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (hk : 2 ≤ k) :
    (chartPacket u hz hk).val none = baseState u := rfl

theorem chart_some (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (hk : 2 ≤ k)
    (i : Nodes k) :
    (chartPacket u hz hk).val (some i) = CFC.sqrt (u.form 1 i.val) := rfl

theorem chart_mass (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i))
    (sub : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin) (hk : 2 ≤ k) :
    let _ := packetRing (nodes_open hk)
    μ (nodes_open hk) (tag (weight k) (chartPacket u hz hk)) = 1 := by
  intro inst
  change (baseState u).trace.re = 1
  rw [(base_state hz sub u).2,Complex.one_re]

end PinnedRates
#print axioms PinnedRates.Nodes
#print axioms PinnedRates.weight
#print axioms PinnedRates.nodes_finite
#print axioms PinnedRates.nodes_open
#print axioms PinnedRates.nodes_positive
#print axioms PinnedRates.chartPacket
#print axioms PinnedRates.chart_none
#print axioms PinnedRates.chart_some
#print axioms PinnedRates.chart_mass