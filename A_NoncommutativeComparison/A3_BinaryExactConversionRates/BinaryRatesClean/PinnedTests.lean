import PinnedSystem
import PinnedChartTensor
import PinnedReadPower
import PinnedGridRead

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ}
open AnchorRates WordFixed AnchorLift Filter
open JointGrid (blockChart)
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

def gridPairs (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (hk : 2 ≤ k) : Set (ℝ × ℝ) :=
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  singlePairs (μ (nodes_open hk)) (Below (weight k)) (shift (weight k))
    (tag (weight k) (chartPacket u hz hk)) (tag (weight k) (chartPacket v hy hk))

def GridBound (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (k₀ : ℕ) (R : ℝ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∀ z ∈ gridPairs hz hy u v hk, z.1 ≤ R*z.2

def GridBlock (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (k₀ a b : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → ∀ hk : 2 ≤ k, ∀ z ∈ gridPairs hz hy u v hk, (a:ℝ)*z.1 ≤ b*z.2

theorem grid_block_slopes (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y)
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin) (hk : 2 ≤ k) (a b : ℕ) :
    pinSlopes (nodes_open hk)
      (chartPacket (blockChart u a) (fcBlock_state hz a) hk)
      (chartPacket (blockChart v b) (fcBlock_state hy b) hk) =
    (fun z : ℝ × ℝ => (a:ℝ)*z.1 - b*z.2) '' gridPairs hz hy u v hk := by
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  unfold pinSlopes
  rw [chart_tensor u hz hk a,chart_tensor v hy hk b]
  exact single_power _ _ (chart_mass u hz hZ hk) (chart_mass v hy hY hk) a b

theorem grid_upper (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y)
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin) (hk : 2 ≤ k) (a b : ℕ) :
    0 ∈ upperBounds (pinSlopes (nodes_open hk)
      (chartPacket (blockChart u a) (fcBlock_state hz a) hk)
      (chartPacket (blockChart v b) (fcBlock_state hy b) hk)) ↔
      ∀ z ∈ gridPairs hz hy u v hk, (a:ℝ)*z.1 ≤ b*z.2 := by
  rw [grid_block_slopes hz hy u v hZ hY hk a b]
  constructor
  · intro h z p
    exact sub_nonpos.mp (h ⟨z,p,rfl⟩)
  · rintro h _ ⟨z,p,rfl⟩
    exact sub_nonpos.mpr (h z p)

theorem grid_tail (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y)
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin) (hk : 2 ≤ k)
    (test : 0 ∈ upperBounds (pinSlopes (nodes_open hk)
      (chartPacket u hz hk) (chartPacket v hy hk))) (η : ℝ) (p : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ Φ : CPTPMap (Fin n → u.F) (Fin n → v.F),
      Φ.apply (tensorPowerMat (baseState u) n) = tensorPowerMat (baseState v) n ∧
      ∀ s, SignedNode (1/k) s →
        Full Φ (tensorPowerMat (CFC.sqrt (u.form 1 s)) n)
          (tensorPowerMat (CFC.sqrt (v.form 1 s)) n) s ((n:ℝ)*η) := by
  let _ := nodes_finite hk
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  have h := source_strict (pin_system (nodes_open hk) (nodes_positive hk))
    (chart_mass u hz hZ hk) (chart_mass v hy hY hk) test p
  filter_upwards [h] with n hn
  obtain ⟨Φ,e,g⟩ := (below_tensor (nodes_open hk) (chartPacket u hz hk)
    (chartPacket v hy hk) n n ((n:ℝ)*η)).mp hn
  exact ⟨Φ,e,fun s hs => g ⟨s,hs⟩⟩

end PinnedRates
#print axioms PinnedRates.gridPairs
#print axioms PinnedRates.GridBound
#print axioms PinnedRates.GridBlock
#print axioms PinnedRates.grid_block_slopes
#print axioms PinnedRates.grid_upper
#print axioms PinnedRates.grid_tail

