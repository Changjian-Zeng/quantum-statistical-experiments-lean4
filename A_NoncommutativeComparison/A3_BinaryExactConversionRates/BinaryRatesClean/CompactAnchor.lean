import AnchorReject
import CompactReject

noncomputable section
namespace ArcOrder
open QuantumCommon QCert BlockDiagMemory WordFixed
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

def CompactAnchorTest (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) (a b : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 0 < k →
    Reject (WordFixed.compressed (swapPair Z) (a * k)) (WordFixed.compressed (swapPair B) (b * k))
      (fcMass {1} (ε * k))

theorem anchor_flat (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (a b k : ℕ) (p : Fin 2 → ℝ) :
    Reject (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k) p ↔
      Reject (WordFixed.compressed (swapPair Z) (a * k))
        (WordFixed.compressed (swapPair B) (b * k)) p := by
  have ez : swapPair (fcBlock Z a) = fcBlock (swapPair Z) a := rfl
  have eb : swapPair (fcBlock B b) = fcBlock (swapPair B) b := rfl
  rw [ez, eb, reject_compressed (swap_state hz) (swap_state hy),
    Nat.mul_comm a k, Nat.mul_comm b k,
    reject_iff (fcBlock_state (fcBlock_state (swap_state hz) a) k)
      (fcBlock_state (fcBlock_state (swap_state hy) b) k),
    reject_iff (fcBlock_state (swap_state hz) (k * a)) (fcBlock_state (swap_state hy) (k * b))]
  obtain ⟨u, v⟩ := jdNest (swapPair Z) k a
  obtain ⟨r, s⟩ := jdNest (swapPair B) k b
  apply not_congr
  exact ⟨fun h => fcFits_post (fcFits_pre v h) r, fun h => fcFits_post (fcFits_pre u h) s⟩

theorem compact_anchor (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (t : HasAnchor B) (a b : ℕ) : CompactAnchorTest Z B a b ↔ 0 < anchorLimit Z B a b := by
  rw [← anchor_reject hz hy t, AnchorReject, CompactAnchorTest]
  exact exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun k => forall_congr' fun _ => (anchor_flat hz hy a b k _).symm

end ArcOrder
#print axioms ArcOrder.CompactAnchorTest
#print axioms ArcOrder.anchor_flat
#print axioms ArcOrder.compact_anchor
