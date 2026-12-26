import QuantumCommon.WinSlope

/-! A local exponential bound cancels against the gain in the logarithm.
Only the logarithm of the lower base needs an upper bound. -/

noncomputable section
namespace QuantumCommon
open Real
set_option maxHeartbeats 1200000

variable {x y L s t : ℝ}

private theorem winPoly_mul (hx : 0 < x) (s : ℝ) :
    s * winSlope x s = exp (log x * s) - 1 := by
  by_cases h : s = 0
  · simp [h]
  rw [winSlope,ite_eq_right h,← mul_assoc,mul_inv_cancel₀ h,one_mul,rpow_def_of_pos hx]

private theorem winPoly_tangent (a b : ℝ) :
    exp a - exp b ≤ (a-b) * exp a := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,sub_add_cancel] at h
  linarith only [h]

private theorem winPoly_lower (hx : 0 < x) (hs : 0 ≤ s) :
    log x ≤ winSlope x s := by
  rcases hs.eq_or_lt with h|h
  · simp [← h,winSlope]
  apply (mul_le_mul_iff_right₀ h).mp
  rw [winPoly_mul hx]
  linarith only [add_one_le_exp (log x*s)]

private theorem winPoly_upper (hx : 0 < x) (hs : 0 ≤ s) :
    winSlope x s ≤ log x * exp (log x*s) := by
  rcases hs.eq_or_lt with h|h
  · simp [← h,winSlope]
  apply (mul_le_mul_iff_right₀ h).mp
  rw [winPoly_mul hx]
  have he := winPoly_tangent (log x*s) 0
  rw [exp_zero] at he
  linarith only [he]

private theorem winPoly_gain (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) :
    (log y - log x) * exp (log x*s) ≤ winSlope y s - winSlope x s := by
  rcases hs.eq_or_lt with h|h
  · simp [← h,winSlope]
  apply (mul_le_mul_iff_right₀ h).mp
  rw [mul_sub s,winPoly_mul hx,winPoly_mul hy]
  linarith only [winPoly_tangent (log x*s) (log y*s)]

private theorem winPoly_lip (hx : 0 < x) (ha : 0 ≤ log x)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    winSlope x t - winSlope x s ≤ (log x)^2 * exp (log x*t) * |s-t| := by
  rcases lt_trichotomy s t with h|h|h
  · rw [abs_of_neg (sub_neg.mpr h),neg_sub]
    have he := winPoly_tangent (log x*t) 0
    rw [exp_zero] at he
    have hm : log x * exp (log x*t) - winSlope x s ≤ (log x)^2 * exp (log x*t) * t := by
      linarith only [mul_le_mul_of_nonneg_left he ha, winPoly_lower hx hs]
    have hd := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.le)
    apply (mul_le_mul_iff_right₀ (hs.trans_lt h)).mp
    linarith only [hd,winPoly_tangent (log x*t) (log x*s),winPoly_mul hx s,winPoly_mul hx t]
  · simp [h]
  · apply le_trans _ (by positivity : 0 ≤ (log x)^2 * exp (log x*t) * |s-t|)
    rw [sub_nonpos]
    apply (mul_le_mul_iff_right₀ (ht.trans_lt h)).mp
    have hm := mul_le_mul_of_nonneg_left (winPoly_upper hx ht) (sub_nonneg.mpr h.le)
    linarith only [hm,winPoly_tangent (log x*t) (log x*s),winPoly_mul hx s,winPoly_mul hx t]

theorem winPolySlope (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ Real.log x)
    (hb : Real.log x ≤ L) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : L*|s-t| ≤ 1) (h₂ : L^2*Real.exp 1*|s-t| ≤ Real.log y - Real.log x) :
    winSlope x t ≤ winSlope y s := by
  have hl : log x * t ≤ 1 + log x*s := by
    have he : log x * (t-s) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _ : t-s ≤ |s-t|)
        ha).trans ((mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans h₁)
    linarith only [he]
  have he : exp (log x*t) ≤ exp 1 * exp (log x*s) := by
    rw [← exp_add]
    exact exp_le_exp.mpr hl
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ ha hb 2) he (exp_pos _).le (sq_nonneg L)) (abs_nonneg (s-t))
  have h := (winPoly_lip hx ha hs ht).trans hm
  linarith only [h,mul_le_mul_of_nonneg_right h₂ (exp_pos (log x*s)).le,winPoly_gain hx hy hs]

end QuantumCommon
