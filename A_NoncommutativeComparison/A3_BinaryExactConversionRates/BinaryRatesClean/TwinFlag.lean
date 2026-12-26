import FlagCost
import TwinCost

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory
set_option maxHeartbeats 1000000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

def FlaggedOne (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G) : Prop :=
  ∀ s : ℝ, 0 < s → FcAtLeastOne (fcRows X (fcMass {1} s)) Y

theorem zero_flag (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (t : LinearMap.range (B 1).mulVecLin ≤ LinearMap.range (B 0).mulVecLin) :
    fcLimit Z B {1} = 0 ↔ FlaggedOne Z B := by
  constructor
  · intro e s hs
    exact (flag_rate hz hy h t hs).mpr (e.le.trans hs.le)
  · intro p
    have nn := (fcLimit_spec hz hy (fcAt_one_of_range hz hy t)).2.1
    by_contra ne
    have pos := lt_of_le_of_ne nn (Ne.symm ne)
    exact (half_lt_self pos).not_ge ((flag_rate hz hy h t (half_pos pos)).mp (p _ (half_pos pos)))

theorem twin_flag (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin) (a b : ℕ) :
    anchorLimit Z B a b = 0 ∧ anchorLimit (swapPair Z) (swapPair B) a b = 0 ↔
      FlaggedOne (swapPair (fcBlock Z a)) (swapPair (fcBlock B b)) ∧
      FlaggedOne (fcBlock Z a) (fcBlock B b) := by
  rw [anchorLimit, anchorLimit, swap_block_twice, swap_block_twice]
  refine and_congr (zero_flag (swap_state (fcBlock_state hz a)) (swap_state (fcBlock_state hy b))
    ?_ ?_) (zero_flag (fcBlock_state hz a) (fcBlock_state hy b)
      (tensor_range_mono h.ge a) (tensor_range_mono t.ge b))
  · simpa only [swapPair, Equiv.swap_apply_left, Equiv.swap_apply_right, HasAnchor] using
      anchor_block hz h.le a
  · simpa only [swapPair, Equiv.swap_apply_left, Equiv.swap_apply_right, HasAnchor] using
      anchor_block hy t.le b

end ArcOrder
#print axioms ArcOrder.FlaggedOne
#print axioms ArcOrder.zero_flag
#print axioms ArcOrder.twin_flag
