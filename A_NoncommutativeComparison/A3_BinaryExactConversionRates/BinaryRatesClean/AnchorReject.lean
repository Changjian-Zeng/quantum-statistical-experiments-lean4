import DualExistence
import CostGap

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory Filter

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

def AnchorReject (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) (a b : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 0 < k →
    Reject (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
      (fcMass {1} (ε * k))

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
include hz hy

theorem reject_block_iff (J : Finset (Fin 2)) {ε : ℝ} (p : 0 < ε) (k : ℕ) :
    Reject (fcBlock Z k) (fcBlock B k) (fcMass J (ε * k)) ↔
      ¬ FcAt (fcBlock Z k) (fcBlock B k) J (ε * k) := by
  rw [reject_iff (fcBlock_state hz k) (fcBlock_state hy k), FcAt,
    and_iff_right (mul_nonneg p.le (Nat.cast_nonneg k))]

theorem reject_tail (J : Finset (Fin 2)) {ε : ℝ} (p : 0 < ε) :
    (∀ k : ℕ, 0 < k → Reject (fcBlock Z k) (fcBlock B k) (fcMass J (ε * k))) ↔
    ∀ᶠ k : ℕ in atTop, Reject (fcBlock Z k) (fcBlock B k) (fcMass J (ε * k)) := by
  constructor
  · exact fun h => (eventually_gt_atTop 0).mono fun k pk => h k pk
  · intro h k pk
    obtain ⟨N,g⟩ := eventually_atTop.1 h
    apply (reject_block_iff hz hy J p k).mpr
    intro e
    have r := g (N*k) (Nat.le_mul_of_pos_right N pk)
    apply (reject_block_iff hz hy J p (N*k)).mp r
    rw [Nat.cast_mul, mul_left_comm]
    exact fcAt_transport (jdNest Z N k).2 (jdNest B N k).1
      (fcAt_power (fcBlock_state hz k) (fcBlock_state hy k) e N)

theorem anchor_reject (t : HasAnchor B) (a b : ℕ) :
    AnchorReject Z B a b ↔ 0 < anchorLimit Z B a b := by
  rw [AnchorReject, limit_gap hz hy t a b]
  apply exists_congr
  intro ε
  apply and_congr_right
  intro p
  exact forall_congr' fun k => forall_congr' fun _ =>
    reject_block_iff (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
      {1} p k

theorem anchor_reject_tail (a b : ℕ) :
    AnchorReject Z B a b ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop,
      Reject (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
        (fcMass {1} (ε * k)) := by
  exact exists_congr fun _ => and_congr_right fun p =>
    reject_tail (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b)) {1} p

end ArcOrder
#print axioms ArcOrder.AnchorReject
#print axioms ArcOrder.reject_block_iff
#print axioms ArcOrder.reject_tail
#print axioms ArcOrder.anchor_reject
#print axioms ArcOrder.anchor_reject_tail
