import PinRevEqualChart

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}
open WordFixed AnchorLift PinOrd
variable {G : Type} [Fintype G] [DecidableEq G]

open SlopeForms ArcOrder
variable {Z : Fin 2 → Sq D} {B : Fin 2 → Sq G} {R : ℝ}
variable [Fintype L] [DecidableEq L]

theorem equal_comparison (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hZ : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (hB : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
    (u : Charts Z) (v : Charts B) (hr : 0 ≤ R) (p : R ∈ lowerBounds (unitValues u v hz hy))
    {f : Packet L → ℝ} (hw : ClosedPowers w) (r : ClosedReading w f) (a : L → Fin 2) :
    log (f (sample u hz a w)) ≤ R * log (f (sample v hy a w)) := by
  obtain ⟨c,hc,d⟩ := lift_ordinary hw r a
  have t := unit_log hz hy hZ.le hB.le u v hr p hc d
  rw [unit_lift hz hZ,unit_lift hy hB] at t
  exact t

end PinRev
#print axioms PinRev.equal_comparison

namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory Real WordFixed SlopeForms ArcOrder PinOrd PinRev
open scoped MatrixOrder ComplexOrder NNReal
set_option maxHeartbeats 1500000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k : ℕ} {R : ℝ}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y)

include hz hy hZ hY

theorem equal_positive_log (hk : 2 ≤ k)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (unitValues u v hz hy)) :
    let _ := packetRing (nodes_open hk)
    let _ := packetAlgebra (nodes_open hk)
    ∀ σ : Space (weight k) →+* ℝ, (∀ a, 0 ≤ σ a) →
      (∀ (c : ℝ≥0) a, σ (c • a) = (c:ℝ) * σ a) →
      (∀ a b, Below (weight k) a b → σ a ≤ σ b) →
      log (σ (tag (weight k) (chartPacket u hz hk))) ≤
        R * log (σ (tag (weight k) (chartPacket v hy hk))) := by
  intro inst alg σ hn hs hm
  classical
  have : Finite (Nodes k) := nodes_finite hk
  let _ := Fintype.ofFinite (Nodes k)
  have r := read_anchor (nodes_open hk) σ hn hs hm
  have t := equal_comparison hz hy hZ hY u v hr p (powers_closed (nodes_open hk)) r
    (row (Nodes k))
  rw [sample_anchor hz hZ.le u hk,sample_anchor hy hY.le v hk] at t
  exact t

theorem equal_swap_log (u' : Charts (swapPair Z)) (v' : Charts (swapPair Y)) (hk : 2 ≤ k)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (unitValues u v hz hy)) :
    let _ := packetRing (nodes_open hk)
    let _ := packetAlgebra (nodes_open hk)
    ∀ σ : Space (weight k) →+* ℝ, (∀ a, 0 ≤ σ a) →
      (∀ (c : ℝ≥0) a, σ (c • a) = (c:ℝ) * σ a) →
      (∀ a b, Below (weight k) a b → σ a ≤ σ b) →
      log (σ (tag (weight k) (chartPacket u' (swap_state hz) hk))) ≤
        R * log (σ (tag (weight k) (chartPacket v' (swap_state hy) hk))) := by
  intro inst alg σ hn hs hm
  classical
  have : Finite (Nodes k) := nodes_finite hk
  let _ := Fintype.ofFinite (Nodes k)
  have r := read_anchor (nodes_open hk) σ hn hs hm
  have t := equal_comparison hz hy hZ hY u v hr p (powers_closed (nodes_open hk)) r
    (fun i => Equiv.swap (0:Fin 2) 1 (row (Nodes k) i))
  rw [swap_reading hz u r u' (row (Nodes k)),swap_reading hy v r v' (row (Nodes k)),
    sample_anchor (swap_state hz) (anchor_swap hZ.ge) u' hk,
    sample_anchor (swap_state hy) (anchor_swap hY.ge) v' hk] at t
  exact t

end PinnedRates
#print axioms PinnedRates.equal_positive_log
#print axioms PinnedRates.equal_swap_log