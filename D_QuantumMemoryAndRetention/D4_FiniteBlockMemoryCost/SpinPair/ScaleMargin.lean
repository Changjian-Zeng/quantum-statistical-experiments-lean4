import ScaleThreshold

noncomputable section
namespace GroupScales
open Real

variable {N d c : ℝ}

theorem scale_root (hn : 0 ≤ N) :
    √(N ^ (-(2:ℝ)/3)) = (N ^ ((1:ℝ)/3))⁻¹ := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hn,
    show (-(2:ℝ)/3)*(1/2) = -(1/3:ℝ) by ring,Real.rpow_neg hn]

theorem scale_margin (hn : 0 ≤ N) (hc : 0 < c) (hd : 0 ≤ d) :
    gapFactor c * min 1 (d / N ^ ((1:ℝ)/3)) ≤
      min 1 (c*d*√(N ^ (-(2:ℝ)/3))) / 2 := by
  rw [scale_root hn,div_eq_mul_inv d,mul_assoc c]
  let z := d * (N ^ ((1:ℝ)/3))⁻¹
  have z0 : 0 ≤ z := by unfold z; positivity
  have e : min 1 c * min 1 z ≤ min 1 (c*z) := by
    have nz := le_min zero_le_one z0
    refine le_min ?_ (mul_le_mul (min_le_right _ _) (min_le_right _ _) nz hc.le)
    exact (mul_le_mul (min_le_left _ _) (min_le_left _ _) nz zero_le_one).trans_eq (one_mul _)
  unfold gapFactor
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right e (by norm_num)

theorem scale_coarse (hn : 1 ≤ N) (hc : 0 < c) (hd : 1 ≤ d) :
    gapFactor c / (N+1) ≤ gapFactor c * min 1 (d / N ^ ((1:ℝ)/3)) := by
  have n : 0 < N := lt_of_lt_of_le zero_lt_one hn
  have y : 0 < N ^ ((1:ℝ)/3) := by positivity
  have h : N ^ ((1:ℝ)/3) ≤ N+1 :=
    (Real.rpow_le_self_of_one_le hn (by norm_num)).trans (by linarith)
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (gap_factor_bounds hc).1.le
  · exact (div_le_one (by positivity)).mpr (by linarith)
  exact (one_div_le_one_div_of_le y h).trans (div_le_div_of_nonneg_right hd y.le)

theorem scale_width {K ε : ℝ}
    (h : K ≤ (8 + 32/(c^2*(ε/2))) * (1+N/d^3)) :
    K ≤ (8 + 64/(c^2*ε)) * (1+N/d^3) := by
  rw [show 32/(c^2*(ε/2)) = 64/(c^2*ε) by
    rw [← mul_div_assoc,div_div_eq_mul_div]
    norm_num] at h
  exact h

end GroupScales
