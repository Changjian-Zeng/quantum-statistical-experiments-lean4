import TargetCost
import LimitNonnegative

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory Filter
set_option maxHeartbeats 280000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))

theorem reverse_at {s : ℝ} (h : FcAt (swapPair Z) (swapPair B) {1} s) :
    FcAt Z B {0} s := by
  obtain ⟨p, Φ, a⟩ := h
  refine ⟨p, Φ, ?_⟩
  intro i
  fin_cases i
  · simpa [swapPair, fcMass] using a 1
  · simpa [swapPair, fcMass] using a 0

omit [Fintype I] [DecidableEq I] in
theorem swap_block_twice (Z : Fin 2 → Sq I) (n : ℕ) :
    swapPair (fcBlock (swapPair Z) n) = fcBlock Z n := by
  funext i
  simp only [swapPair, fcBlock, Equiv.swap_apply_self]

include hz hy

theorem anchor_required (t : HasAnchor B) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (f : StrictAt Z B ((b : ℝ) / a)) : anchorLimit Z B a b = 0 := by
  apply cost_one (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
  · simpa only [swapPair, Equiv.swap_apply_left, Equiv.swap_apply_right, HasAnchor] using
      anchor_block hy t b
  · rw [FcAtLeastOne, swap_blocks]
    exact (grouped_rate hz hy ha hb).mp f

variable (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (f : StrictAt Z B ((b : ℝ) / a))

include t ha hb f

theorem twin_required :
    anchorLimit Z B a b = 0 ∧ anchorLimit (swapPair Z) (swapPair B) a b = 0 := by
  refine ⟨anchor_required hz hy t.le ha hb f, ?_⟩
  apply anchor_required (swap_state hz) (swap_state hy) (anchor_swap t.ge) ha hb
  rw [StrictAt, swap_blocks]
  exact f

theorem twin_eventually (ε : ℝ) (p : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k) {1} (ε * k) ∧
    FcAt (fcBlock (fcBlock Z a) k) (fcBlock (fcBlock B b) k) {1} (ε * k) := by
  obtain ⟨l, r⟩ := twin_required hz hy t ha hb f
  refine ((anchor_eventually hz hy t.le a b).mp l ε p).and ?_
  have z := (anchor_eventually (swap_state hz) (swap_state hy) (anchor_swap t.ge) a b).mp r ε p
  rw [swap_block_twice, swap_block_twice] at z
  exact z

theorem twin_witness (ε : ℝ) (p : 0 < ε) : ∃ k : ℕ, 0 < k ∧
    FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k) {1} (ε * k) ∧
    FcAt (fcBlock (fcBlock Z a) k) (fcBlock (fcBlock B b) k) {1} (ε * k) :=
  ((eventually_gt_atTop 0).and (twin_eventually hz hy t ha hb f ε p)).exists

theorem twin_plain (ε : ℝ) (p : 0 < ε) : ∀ᶠ k : ℕ in atTop,
    FcAt (fcBlock (fcBlock Z a) k) (fcBlock (fcBlock B b) k) {0} (ε * k) ∧
    FcAt (fcBlock (fcBlock Z a) k) (fcBlock (fcBlock B b) k) {1} (ε * k) := by
  filter_upwards [twin_eventually hz hy t ha hb f ε p] with k hk
  exact ⟨reverse_at (Z := fcBlock (fcBlock Z a) k) (B := fcBlock (fcBlock B b) k) hk.1, hk.2⟩

end ArcOrder
#print axioms ArcOrder.reverse_at
#print axioms ArcOrder.swap_block_twice
#print axioms ArcOrder.anchor_required
#print axioms ArcOrder.twin_required
#print axioms ArcOrder.twin_eventually
#print axioms ArcOrder.twin_witness
#print axioms ArcOrder.twin_plain
