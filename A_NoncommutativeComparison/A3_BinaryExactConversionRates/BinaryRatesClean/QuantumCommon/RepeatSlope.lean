import QuantumCommon.BlockRate

/-! A uniform additive loss disappears under exact repetition. -/
namespace QuantumCommon

theorem remove_constant {F : ℕ → ℕ → Prop} (hs : BlockStable F) {r c : ℝ}
    (hb : ∀ n m, F n m → (m:ℝ) ≤ r * n + c) {n m : ℕ}
    (h : F n m) : (m:ℝ) ≤ r * n := by
  by_contra! hbad
  have hd : 0 < (m:ℝ) - r*n := sub_pos.mpr hbad
  obtain ⟨k,hk⟩ := exists_nat_gt (c / ((m:ℝ) - r*n))
  have hfar := (div_lt_iff₀ hd).mp hk
  have hu := hb _ _ (repeat_block hs h k)
  rw [Nat.cast_mul, Nat.cast_mul] at hu
  linarith only [hfar, hu]

end QuantumCommon
