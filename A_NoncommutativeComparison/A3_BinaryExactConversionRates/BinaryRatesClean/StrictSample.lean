import MeshExact

noncomputable section
namespace AnchorLift
open Matrix QuantumCommon QCert BlockDiagMemory
set_option maxHeartbeats 1500000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem block_ratio (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∀ r : ℝ, 0 ≤ r → r < (b : ℝ)/a → EventuallyFloor (plainBlocks Z Y) r) ↔
      FcAtLeastOne (fcBlock Z a) (fcBlock Y b) := by
  have pa : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have pb : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · intro h r hr lt
    have q : r * (b : ℝ) / a < (b : ℝ) / a :=
      (div_lt_div_iff_of_pos_right pa).mpr (mul_lt_of_lt_one_left pb lt)
    obtain ⟨N,v⟩ := h _ (by positivity) q
    refine ⟨N, fun n hn => ?_⟩
    have t := v (n*a) (hn.trans (Nat.le_mul_of_pos_right n ha))
    have u : ⌊r*n⌋₊ * b ≤ ⌊r * (b : ℝ) / a * (↑(n*a) : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [Nat.cast_mul, Nat.cast_mul,
        show r * (b : ℝ) / a * (n * (a : ℝ)) = r * n * (b : ℝ) by field_simp]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) pb.le
    exact exact_trans (jdNest Z n a).1
      (exact_trans ((plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2)).down t u)
        (jdNest Y ⌊r*n⌋₊ b).2)
  · intro h r hr lt
    exact WindowBridge.ungroup hz hy ha hb hr ((lt_div_iff₀ pa).mp lt) h

theorem mesh_ratio (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (p : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (k₀ : ℕ) :
    (∀ r : ℝ, 0 ≤ r → r < (b : ℝ)/a → EventuallyFloor (plainBlocks Z Y) r) ↔
      MeshAt (fcBlock Z a) (fcBlock Y b) k₀ 0 := by
  have x := reverse_state (fcBlock_state hz a)
  have y := reverse_state (fcBlock_state hy b)
  have t := tensor_range_mono hY b
  have c := fcRate_single x y (strict_block_range hz p ha)
  rw [FcAtLeastOne, reverse_blocks] at c
  rw [block_ratio hz hy ha hb, mesh_iff (fcBlock_state hz a) (fcBlock_state hy b)
    (tensor_range_mono p.le a) t k₀ le_rfl]
  constructor
  · exact fun h => (c.mp h).2.le
  · intro h
    exact c.mpr ⟨t, le_antisymm h (fcLimit_spec x y (fcAt_one_of_range x y t)).2.1⟩

end AnchorLift
#print axioms AnchorLift.block_ratio
#print axioms AnchorLift.mesh_ratio
