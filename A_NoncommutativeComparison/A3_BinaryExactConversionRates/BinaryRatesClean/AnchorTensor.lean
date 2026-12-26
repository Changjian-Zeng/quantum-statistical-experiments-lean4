import TwinAnchor

noncomputable section
namespace ArcOrder
open Matrix QuantumCommon QCert BlockDiagMemory WordFixed

variable {I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

theorem anchor_iff_block (hz : ∀ i, IsQuantumState (Z i)) {a : ℕ} (ha : 0 < a) :
    HasAnchor (fcBlock Z a) ↔ HasAnchor Z := by
  have drop : Exact (fcBlock Z a) Z :=
    exact_trans (discard_power Z (fun i => (hz i).2) ha) (single_copy_out Z)
  exact ⟨fun h => anchor_exact (fcBlock_state hz a) h drop, fun h => anchor_block hz h a⟩

theorem strict_anchor_block (hz : ∀ i, IsQuantumState (Z i)) {a : ℕ} (ha : 0 < a)
    (p : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin) :
    LinearMap.range (fcBlock Z a 0).mulVecLin < LinearMap.range (fcBlock Z a 1).mulVecLin := by
  refine lt_of_le_not_ge (anchor_block hz p.le a) ?_
  intro h
  have r := (anchor_iff_block (swap_state hz) ha).mp (anchor_swap (Z := fcBlock Z a) h)
  apply p.not_ge
  simpa only [HasAnchor, swapPair, Equiv.swap_apply_left, Equiv.swap_apply_right] using r

end ArcOrder
#print axioms ArcOrder.anchor_iff_block
#print axioms ArcOrder.strict_anchor_block
