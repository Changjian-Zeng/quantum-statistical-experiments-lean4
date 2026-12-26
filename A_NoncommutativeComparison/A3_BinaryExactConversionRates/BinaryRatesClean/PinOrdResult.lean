import PinOrdTransfer

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

open ArcOrder WordFixed CircleRead SlopeForms PinOrd
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k : ℕ} {R : ℝ}

theorem positive_log (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : HasAnchor Z) (hY : HasAnchor Y) (u : Charts Z) (v : Charts Y) (hk : 2 ≤ k)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (fixedValues u v hz hy)) :
    let _ := packetRing (nodes_open hk)
    let _ := packetAlgebra (nodes_open hk)
    ∀ σ : Space (weight k) →+* ℝ, (∀ a, 0 ≤ σ a) →
      (∀ (c : ℝ≥0) (a), σ (c • a) = (c : ℝ) * σ a) →
      (∀ a b, Below (weight k) a b → σ a ≤ σ b) →
      log (σ (tag (weight k) (chartPacket u hz hk))) ≤
        R * log (σ (tag (weight k) (chartPacket v hy hk))) := by
  intro inst alg σ pn sc mono
  classical
  have : Finite (Nodes k) := nodes_finite hk
  let _ := Fintype.ofFinite (Nodes k)
  have r := read_anchor (nodes_open hk) σ pn sc mono
  have t := log_sample hz hy hZ hY u v hr p (row (Nodes k))
    (powers_closed (nodes_open hk)) r (fun _ => row_zero) (fun _ => row_one (nodes_open hk))
  rw [sample_anchor hz hZ u hk,sample_anchor hy hY v hk] at t
  exact t

theorem positive_slope (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : HasAnchor Z) (hY : HasAnchor Y) (u : Charts Z) (v : Charts Y) (hk : 2 ≤ k)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (fixedValues u v hz hy)) :
    let _ := packetRing (nodes_open hk)
    let _ := packetAlgebra (nodes_open hk)
    ∀ σ : Space (weight k) →+* ℝ, (∀ a, 0 ≤ σ a) →
      (∀ (c : ℝ≥0) (a), σ (c • a) = (c : ℝ) * σ a) →
      1 < σ (shift (weight k) 1) → (∀ a b, Below (weight k) a b → σ a ≤ σ b) →
      log (σ (tag (weight k) (chartPacket u hz hk))) / log (σ (shift (weight k) 1)) ≤
        R * (log (σ (tag (weight k) (chartPacket v hy hk))) / log (σ (shift (weight k) 1))) := by
  intro inst alg σ pn sc gt mono
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (positive_log hz hy hZ hY u v hk hr p σ pn sc mono)
    (log_nonneg gt.le)

end PinnedRates
#print axioms PinnedRates.positive_log
#print axioms PinnedRates.positive_slope
