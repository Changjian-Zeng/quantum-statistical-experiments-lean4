import QuantumCommon.BlockRate

/-! A uniform loss of one output per group of k+1 copies.
The perturbation or auxiliary mechanism supplying a repair may vary with k. -/
namespace QuantumCommon

/-- Repeat a feasible block k+1 times to avoid any divisibility requirement
on its output length. Only G is used in the repetition. -/
theorem repair_upper {F G : ℕ → ℕ → Prop} {a : ℝ} {k : ℕ}
    (hs : BlockStable G) (ha : a ∈ upperBounds (blockSlopes F)) (hk : 0 < k)
    (hc : ∀ n l : ℕ, G n ((k+1)*l) → F n (k*l)) :
    a * ((k:ℝ)+1) / k ∈ upperBounds (blockSlopes G) := by
  rintro _ ⟨n,m,hn,hm,rfl⟩
  have hrep := repeat_block hs hm (k+1)
  rw [Nat.mul_comm m] at hrep
  have hn' : 0 < n*(k+1) := Nat.mul_pos hn (Nat.succ_pos _)
  have hb : (↑(k*m : ℕ):ℝ) / (↑(n*(k+1) : ℕ):ℝ) ≤ a :=
    ha ⟨_,_,hn',hc _ _ hrep,rfl⟩
  have hmul := (div_le_iff₀ (by exact_mod_cast hn' : (0:ℝ) < (↑(n*(k+1) : ℕ):ℝ))).mp hb
  push_cast at hmul
  rw [le_div_iff₀ (by exact_mod_cast hk : (0:ℝ) < k),div_mul_eq_mul_div,
    div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  linarith

/-- The family of upper bounds suffices even when no fixed k is exact. -/
theorem repair_limit {r a : ℝ}
    (h : ∀ k : ℕ, 0 < k → r ≤ a * ((k:ℝ)+1) / k) : r ≤ a := by
  by_contra! hlt
  have hd := sub_pos.mpr hlt
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (a / (r-a)))
  obtain ⟨hk0,hka⟩ := max_lt_iff.mp hk
  have hs := (le_div_iff₀ hk0).mp (h k (by exact_mod_cast hk0))
  have hbig := (div_lt_iff₀ hd).mp hka
  linarith

end QuantumCommon

