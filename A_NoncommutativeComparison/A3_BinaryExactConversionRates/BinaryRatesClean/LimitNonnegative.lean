import AnchorCost

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory Filter
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

theorem anchor_feasible (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (t : HasAnchor B) (a b : ℕ) :
    ∃ c, FcAt (swapPair (fcBlock Z a)) (swapPair (fcBlock B b)) {1} c := by
  apply fcAt_one_of_range (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
  simpa only [swapPair, Equiv.swap_apply_left, Equiv.swap_apply_right, HasAnchor] using
    anchor_block hy t b

theorem anchor_eventually (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (t : HasAnchor B) (a b : ℕ) :
    anchorLimit Z B a b = 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
        {1} (ε * k) := by
  have x := swap_state (fcBlock_state hz a)
  have y := swap_state (fcBlock_state hy b)
  rw [anchorLimit, fcLimit_zero_criterion x y (anchor_feasible hz hy t a b)]
  apply forall_congr'
  intro ε
  apply forall_congr'
  intro p
  apply eventually_congr
  exact Eventually.of_forall fun k => by
    rw [mul_comm ε]
    exact fcRows_power_iff x (fcBlock_state y k) p.le k

theorem anchor_nn (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (_h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B) {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b) :
    0 ≤ anchorLimit Z B a b :=
  (fcLimit_spec (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
    (anchor_feasible hz hy t a b)).2.1

theorem anchor_positive (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < anchorLimit Z B a b ↔ ¬ StrictAt Z B ((b : ℝ) / a) := by
  rw [anchor_cost hz hy h ha hb, and_iff_right t]
  exact ⟨fun p => p.ne', fun ne => lt_of_le_of_ne (anchor_nn hz hy h t ha hb) (Ne.symm ne)⟩

theorem anchor_witness (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    anchorLimit Z B a b = 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
      FcAt (fcBlock (swapPair (fcBlock Z a)) k) (fcBlock (swapPair (fcBlock B b)) k)
        {1} (ε * k) := by
  constructor
  · intro z ε p
    exact ((eventually_gt_atTop 0).and ((anchor_eventually hz hy t a b).mp z ε p)).exists
  · intro w
    have nn := anchor_nn hz hy h t ha hb
    by_contra ne
    have pos := lt_of_le_of_ne nn (Ne.symm ne)
    obtain ⟨k, pk, r⟩ := w _ (half_pos pos)
    have d := fcLimit_le (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
      (anchor_feasible hz hy t a b) pk r
    rw [mul_div_cancel_right₀ _ (Nat.cast_pos.mpr pk).ne'] at d
    exact (half_lt_self pos).not_ge d

end ArcOrder
#print axioms ArcOrder.anchor_feasible
#print axioms ArcOrder.anchor_eventually
#print axioms ArcOrder.anchor_nn
#print axioms ArcOrder.anchor_positive
#print axioms ArcOrder.anchor_witness
