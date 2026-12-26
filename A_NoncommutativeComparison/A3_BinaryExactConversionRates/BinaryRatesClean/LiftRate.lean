import ReverseRows

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem strict_block_range (hz : ∀ i, IsQuantumState (Z i))
    (p : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    {a : ℕ} (ha : 0 < a) :
    LinearMap.range (fcBlock Z a 0).mulVecLin < LinearMap.range (fcBlock Z a 1).mulVecLin := by
  refine lt_of_le_not_ge (tensor_range_mono p.le a) ?_
  intro e
  have drop : Exact (fcBlock Z a) Z :=
    exact_trans (discard_power Z (fun i => (hz i).2) ha) (single_copy_out Z)
  obtain ⟨Φ, f⟩ := drop
  have h := channel_range_mono Φ (fcBlock_state hz a 1).1 (fcBlock_state hz a 0).1 e
  rw [f,f] at h
  exact p.not_ge h

theorem pinned_rate (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (p : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (cost : fcLimit (reverseRows (fcBlock Z a)) (reverseRows (fcBlock Y b)) {1} = 0)
    {r : ℝ} (hr : 0 ≤ r) (lt : r*a < b) : EventuallyFloor (plainBlocks Z Y) r := by
  have h := (fcRate_single (reverse_state (fcBlock_state hz a))
    (reverse_state (fcBlock_state hy b)) (strict_block_range hz p ha)).mpr
      ⟨tensor_range_mono hY b,cost⟩
  rw [FcAtLeastOne, reverse_blocks] at h
  exact WindowBridge.ungroup hz hy ha hb hr lt h

end AnchorLift
#print axioms AnchorLift.strict_block_range
#print axioms AnchorLift.pinned_rate
