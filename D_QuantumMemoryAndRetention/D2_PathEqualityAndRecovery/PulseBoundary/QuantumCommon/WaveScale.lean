import QuantumCommon.Core

/-! Inverting a minimum of two lower bounds. -/
namespace QuantumCommon

theorem band_scale {n d C : ℝ} {k : ℕ}
    (hn : 0 ≤ n) (hd : 0 ≤ d) (hc : 0 < C)
    (h : C * min (Real.sqrt (n/(1+d))) (n/(1+d)^3) ≤ (k : ℝ)) :
    n ≤ max (((k : ℝ)/C)^2) ((k : ℝ)/C) * (1+d)^3 := by
  have hd' : 0 < 1+d := by positivity
  rw [mul_comm C, ← le_div_iff₀ hc, min_le_iff] at h
  rcases h with h | h
  · have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (div_nonneg hn hd'.le), div_le_iff₀ hd'] at hs
    exact hs.trans (mul_le_mul (le_max_left _ _) (by nlinarith [sq_nonneg d, pow_nonneg hd 3])
      hd'.le ((sq_nonneg _).trans (le_max_left _ _)))
  rw [div_le_iff₀ (pow_pos hd' 3)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hd' 3).le)

end QuantumCommon
