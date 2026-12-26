import QuantumCommon.ArcConclusion

noncomputable section
namespace QuantumCommon
open Real

variable {C k n d K : ℝ}

/-- Exact inverse at finite block length. -/
theorem window_loss_iff (hC : 0 < C) (hk : 0 ≤ k) (hd : 0 ≤ d) :
    C * min (√(n/(1+d))) (n/(1+d)^3) ≤ k ↔
      n ≤ max ((k/C)^2*(1+d)) (k/C*(1+d)^3) := by
  rw [← le_div_iff₀' hC,min_le_iff,le_max_iff,Real.sqrt_le_iff]
  simp only [div_nonneg hk hC.le,true_and,div_le_iff₀ (by positivity : 0 < 1+d),
    div_le_iff₀ (by positivity : 0 < (1+d)^3)]

/-- The two inverse branches cross exactly at n² = K⁵. -/
theorem window_loss_cubic (hK : 0 < K) (hd : 0 ≤ d) (hn₀ : 0 ≤ n) (hn : K^5 ≤ n^2)
    (h : n ≤ max (K^2*(1+d)) (K*(1+d)^3)) :
    n ≤ K*(1+d)^3 := by
  rcases le_max_iff.mp h with h|h
  · have hu := pow_le_pow_left₀ hn₀ h 2
    have hk : K ≤ (1+d)^2 := by
      apply le_of_mul_le_mul_left _ (pow_pos hK 4)
      linarith only [hn,hu]
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ K*(1+d) by positivity)])

  · exact h

theorem window_loss_linear (hK : 0 < K) (hd : 0 ≤ d) (hn : n^2 ≤ K^5)
    (h : n ≤ max (K^2*(1+d)) (K*(1+d)^3)) :
    n ≤ K^2*(1+d) := by
  rcases le_total K ((1+d)^2) with ht|ht
  · apply le_of_sq_le_sq _ (by positivity)
    exact hn.trans (by linarith only [mul_le_mul_of_nonneg_left ht (pow_pos hK 4).le])
  · exact h.trans (max_le le_rfl (by linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ K*(1+d) by positivity)]))

theorem window_loss_cubic_strict (hK : 0 < K) (hd : 0 ≤ d)
    (hbig : 8*K ≤ n) (h : n ≤ K*(1+d)^3) :
    n ≤ 8*K*d^3 := by
  have hd' : 1 ≤ d := by
    by_contra! hd'
    have hh := pow_lt_pow_left₀ (show 1+d < 2 by linarith) (by positivity) (by decide : 3 ≠ 0)
    linarith only [h,hbig,mul_lt_mul_of_pos_left hh hK]
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show 1+d ≤ 2*d by linarith) 3) hK.le])

end QuantumCommon
