import TwinAnchor
import GroupedRate
import AnchorTensor

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory
set_option maxHeartbeats 1200000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}

def anchorLimit (Z : Fin 2 → Sq I) (B : Fin 2 → Sq G) (a b : ℕ) : ℝ :=
  fcLimit (swapPair (fcBlock Z a)) (swapPair (fcBlock B b)) {1}

theorem anchor_single (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin) :
    FcAtLeastOne Z B ↔ HasAnchor B ∧ fcLimit (swapPair Z) (swapPair B) {1} = 0 := by
  have hs : LinearMap.range (swapPair Z 1).mulVecLin <
      LinearMap.range (swapPair Z 0).mulVecLin := by
    simpa only [swapPair, Equiv.swap_apply_left, Equiv.swap_apply_right] using h
  have t := fcRate_single (swap_state hz) (swap_state hy) hs
  rw [FcAtLeastOne, swap_blocks] at t
  simpa only [HasAnchor, FcAtLeastOne, swapPair, Equiv.swap_apply_left,
    Equiv.swap_apply_right] using t

theorem anchor_cost (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    StrictAt Z B ((b : ℝ) / a) ↔ HasAnchor B ∧ anchorLimit Z B a b = 0 := by
  rw [grouped_rate hz hy ha hb,
    anchor_single (fcBlock_state hz a) (fcBlock_state hy b) (strict_anchor_block hz ha h),
    anchor_iff_block hy hb]
  rfl

end ArcOrder
#print axioms ArcOrder.anchorLimit
#print axioms ArcOrder.anchor_single
#print axioms ArcOrder.anchor_cost
