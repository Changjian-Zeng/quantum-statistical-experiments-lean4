import QuantumCommon.WinSlope

/-! One-sided bounds on the divided difference. Monotonicity lets the
    matrix comparison charge the variation to just one side. -/
noncomputable section
namespace QuantumCommon
open Set
set_option maxHeartbeats 1000000

variable {x L s t : ℝ}

theorem winSlope_mul (hx : 0 < x) (s : ℝ) :
    s * winSlope x s = Real.exp (Real.log x * s) - 1 := by
  by_cases hs : s = 0
  · simp [hs]
  rw [winSlope, ite_eq_right hs, ← mul_assoc, mul_inv_cancel₀ hs, one_mul,
    Real.rpow_def_of_pos hx]

theorem winSlope_reflect (hx : 0 < x) (s : ℝ) :
    winSlope x⁻¹ (-s) = -winSlope x s := by
  by_cases hs : s = 0
  · simp [hs, winSlope, Real.log_inv]
  rw [winSlope, winSlope, ite_eq_right (neg_ne_zero.mpr hs), ite_eq_right hs,
    Real.rpow_def_of_pos (inv_pos.mpr hx), Real.rpow_def_of_pos hx,
    Real.log_inv, neg_mul_neg, inv_neg, neg_mul]

theorem winSlope_tangent (a s t : ℝ) :
    Real.exp (a*t) - Real.exp (a*s) ≤ (t-s) * (a * Real.exp (a*t)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*(s-t)))
    (Real.exp_pos (a*t)).le
  rw [← Real.exp_add, show a*t + a*(s-t) = a*s by ring] at h
  linarith only [h]

theorem winSlope_bracket (hx : 0 < x) (hs : 0 ≤ s) :
    Real.log x ≤ winSlope x s ∧ winSlope x s ≤ Real.log x * Real.exp (Real.log x * s) := by
  rcases hs.eq_or_lt with rfl | hp
  · simp [winSlope]
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [winSlope_mul hx]
    linarith only [Real.add_one_le_exp (Real.log x * s)]
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [winSlope_mul hx]
    simpa only [mul_zero, Real.exp_zero, sub_zero] using winSlope_tangent (Real.log x) 0 s

theorem winSlope_mono_pos (hx : 0 < x) (hs : 0 ≤ s) (h : s ≤ t) :
    winSlope x s ≤ winSlope x t := by
  rcases h.eq_or_lt with rfl | hst
  · exact le_rfl
  apply (mul_le_mul_iff_right₀ (hs.trans_lt hst)).mp
  have hm := mul_le_mul_of_nonneg_left (winSlope_bracket hx hs).2 (sub_nonneg.mpr h)
  linarith only [hm, winSlope_tangent (Real.log x) t s, winSlope_mul hx s, winSlope_mul hx t]

theorem winSlope_mono_neg (hx : 0 < x) (ht : t ≤ 0) (h : s ≤ t) :
    winSlope x s ≤ winSlope x t := by
  have he := winSlope_mono_pos (inv_pos.mpr hx) (neg_nonneg.mpr ht) (neg_le_neg h)
  rwa [winSlope_reflect hx, winSlope_reflect hx, neg_le_neg_iff] at he

theorem winSlope_mono (hx : 0 < x) (h : s ≤ t) : winSlope x s ≤ winSlope x t := by
  rcases le_total 0 s with hs | hs
  · exact winSlope_mono_pos hx hs h
  rcases le_total t 0 with ht | ht
  · exact winSlope_mono_neg hx ht h
  exact (winSlope_mono_neg hx le_rfl hs).trans (winSlope_mono_pos hx le_rfl ht)

theorem winSlope_exp_bound {a : ℝ} (hl : |a| ≤ L) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    a * Real.exp (a*t) - a ≤ L^2 * Real.exp L * t := by
  have hL := (abs_nonneg a).trans hl
  have hsq : a^2 ≤ L^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) hl 2
  rcases le_total 0 a with ha | ha
  · have hm : a*t ≤ L := (mul_le_of_le_one_right ha ht').trans ((le_abs_self a).trans hl)
    have he := winSlope_tangent a 0 t
    rw [mul_zero, Real.exp_zero, sub_zero] at he
    have h₁ := mul_le_mul_of_nonneg_left he ha
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul hsq (Real.exp_le_exp.mpr hm) (Real.exp_pos _).le (sq_nonneg L)) ht
    linarith only [h₁,h₂]
  · have h₁ := mul_le_mul_of_nonpos_left (Real.add_one_le_exp (a*t)) ha
    have h₂ := mul_le_mul_of_nonneg_right
      (hsq.trans (le_mul_of_one_le_right (sq_nonneg L) (Real.one_le_exp hL))) ht
    linarith only [h₁,h₂]

theorem winSlope_lip_pos (hx : 0 < x) (hl : |Real.log x| ≤ L) (hs : 0 ≤ s)
    (h : s ≤ t) (ht : t ≤ 1) :
    winSlope x t - winSlope x s ≤ L^2 * Real.exp L * (t-s) := by
  rcases h.eq_or_lt with rfl | hst
  · simp
  apply (mul_le_mul_iff_right₀ (hs.trans_lt hst)).mp
  have he := winSlope_exp_bound hl (hs.trans h) ht
  have hm : Real.log x * Real.exp (Real.log x * t) - winSlope x s ≤ L^2 * Real.exp L * t :=
    (sub_le_sub_left (winSlope_bracket hx hs).1 _).trans he
  have hd := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h)
  linarith only [hd, winSlope_tangent (Real.log x) s t, winSlope_mul hx s, winSlope_mul hx t]

theorem winSlope_lip_neg (hx : 0 < x) (hl : |Real.log x| ≤ L) (hs : -1 ≤ s)
    (h : s ≤ t) (ht : t ≤ 0) :
    winSlope x t - winSlope x s ≤ L^2 * Real.exp L * (t-s) := by
  have hi : |Real.log x⁻¹| ≤ L := by rwa [Real.log_inv, abs_neg]
  have he := winSlope_lip_pos (inv_pos.mpr hx) hi (neg_nonneg.mpr ht)
    (neg_le_neg h) (by linarith)
  rw [winSlope_reflect hx, winSlope_reflect hx] at he
  linarith only [he]

theorem winSlope_lip (hx : 0 < x) (hl : |Real.log x| ≤ L)
    (hs : s ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    winSlope x t - winSlope x s ≤ L^2 * Real.exp L * |s-t| := by
  rcases le_total t s with h | h
  · exact (sub_nonpos.mpr (winSlope_mono hx h)).trans (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  rcases le_total 0 s with hs' | hs'
  · exact winSlope_lip_pos hx hl hs' h ht.2
  rcases le_total t 0 with ht' | ht'
  · exact winSlope_lip_neg hx hl hs.1 h ht'
  linarith only [winSlope_lip_neg hx hl hs.1 hs' le_rfl,
    winSlope_lip_pos hx hl le_rfl ht' ht.2]

end QuantumCommon
