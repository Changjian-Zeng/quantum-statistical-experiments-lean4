import SmallWindows

noncomputable section
namespace QuantumCommon

def altChord (t : ℝ) : ℝ := Real.log ((1 + (3 : ℝ) ^ t) / 2)

theorem altChord_zero : altChord 0 = 0 := by
  norm_num [altChord]

theorem altChord_one : altChord 1 = Real.log 2 := by
  norm_num [altChord]

theorem altChord_convex : ConvexOn ℝ Set.univ altChord := by
  have hd (t : ℝ) : HasDerivAt altChord
      (Real.log 3 * (3 : ℝ) ^ t / (1 + (3 : ℝ) ^ t)) t := by
    have hp := (hasDerivAt_id' t).const_rpow (by norm_num : (0 : ℝ) < 3)
    have h := ((hp.const_add 1).div_const 2).log
      (show (1 + (3 : ℝ) ^ t) / 2 ≠ 0 by positivity)
    unfold altChord
    simpa only [mul_one, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hc : Continuous altChord := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hc.continuousOn
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
  intro x _ y _ h
  rw [(hd x).deriv,(hd y).deriv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 3) h) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  linarith only [he]

theorem altChord_half : altChord (1/2) < Real.log 2 / 2 := by
  rw [altChord, ← Real.sqrt_eq_rpow, ← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.log_lt_log (by positivity)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 2,
    Real.sqrt_nonneg 3, sq_nonneg (Real.sqrt 2 - (1 + Real.sqrt 3) / 2)]

end QuantumCommon
