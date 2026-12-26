import QuantumCommon.WinSlope

noncomputable section
namespace QuantumCommon
open Real

theorem winStep_exp (a b : ℝ) : exp a * (1 + (b-a)) ≤ exp b := by
  rw [add_comm 1]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add, show a+(b-a) = b by ring] at h
  exact h

theorem winStep_lower {x s L : ℝ}
    (h : |log x| ≤ L) (hs : s ∈ Set.Icc (-1:ℝ) 1) :
    exp (-L) ≤ exp (log x*s) := by
  apply exp_le_exp.mpr
  apply (abs_le.mp (show |log x*s| ≤ L from ?_)).1
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hs)).trans h

theorem winStep_gain {x y s L : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : log x ≤ log y) (hl : |log x| ≤ L) (hu : |log y| ≤ L)
    (hs : s ∈ Set.Icc (-1:ℝ) 1) :
    (log y-log x)*exp (-L) ≤ winSlope y s - winSlope x s := by
  have hp := sub_nonneg.mpr h
  rcases lt_trichotomy s 0 with hn|rfl|hn
  · apply (mul_le_mul_of_nonneg_left (winStep_lower hu hs) hp).trans
    rw [winSlope,winSlope,ite_eq_right hn.ne,ite_eq_right hn.ne,
      rpow_def_of_pos hx,rpow_def_of_pos hy,← mul_sub]
    by_contra! hbad
    have hh := mul_lt_mul_of_neg_left hbad hn
    rw [mul_inv_cancel_left₀ hn.ne] at hh
    linarith [winStep_exp (log y*s) (log x*s)]
  · simp only [winSlope,ite_true]
    exact mul_le_of_le_one_right hp (exp_le_one_iff.mpr (by linarith [abs_nonneg (log x)]))
  · apply (mul_le_mul_of_nonneg_left (winStep_lower hl hs) hp).trans
    rw [winSlope,winSlope,ite_eq_right hn.ne',ite_eq_right hn.ne',
      rpow_def_of_pos hx,rpow_def_of_pos hy,← mul_sub]
    rw [le_inv_mul_iff₀ hn]
    linarith [winStep_exp (log x*s) (log y*s)]

end QuantumCommon
