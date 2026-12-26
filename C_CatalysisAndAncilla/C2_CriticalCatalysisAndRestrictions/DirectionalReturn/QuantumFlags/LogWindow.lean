import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Real logarithmic estimates for the rational binary experiment. -/
namespace QuantumFlags
open Set

theorem log_two_upper : Real.log 2 < 694 / 1000 := by
  linarith [Real.log_two_lt_d9]

theorem tangent_error :
    40 * |43566611 / 10^8 - 4 * (4714 / 10000) * Real.log 2 / 3| < 1 / 10^6 := by
  rw [← lt_div_iff₀' (by norm_num : (0 : ℝ) < 40), abs_lt]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem log_likelihood (x : ℝ) (hl : 1 / 8192 < x) (hu : x ≤ 4) :
    |Real.log x| < 10 := by
  rw [abs_lt]
  constructor
  · have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 8192) hl
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, one_div, Real.log_inv, Real.log_pow] at h
    norm_num at h
    linarith [log_two_upper]
  · have hx : 0 < x := by linarith
    linarith [Real.log_le_sub_one_of_pos hx]

/-- The rational minorant touches the logarithm at one. -/
theorem log_ratio (x : ℝ) (hx : 1 ≤ x) : 2 * (x-1) / (x+1) ≤ Real.log x := by
  let f (y : ℝ) := Real.log y - 2 * (y-1) / (y+1)
  have hd (y : ℝ) (hy : 0 < y) :
      HasDerivAt f ((y-1)^2 / (y * (y+1)^2)) y := by
    have hp : 0 < y + 1 := by linarith
    convert (Real.hasDerivAt_log hy.ne').sub
      ((((hasDerivAt_id' y).sub_const 1).const_mul 2).div
        ((hasDerivAt_id' y).add_const 1) hp.ne') using 1
    field_simp
    ring
  have hm : MonotoneOn f (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun y hy =>
      (hd y hy).continuousAt.continuousWithinAt) (fun y hy =>
      (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hp : 0 < y := interior_subset hy
    rw [(hd y hp).deriv]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hp.le (sq_nonneg _))
  have h := hm (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (zero_lt_one.trans_le hx)) hx
  simpa [f, sub_nonneg] using h

end QuantumFlags
