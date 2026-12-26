import UseExchange
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The logarithmic power series for a contraction in a real Banach algebra. -/
noncomputable section
namespace QuantumCommon
open Filter FormalMultilinearSeries
open scoped Topology NNReal ENNReal

def arcTaylor_weights (n : ℕ) : ℝ := -(n : ℝ)⁻¹

theorem arcTaylor_scalar {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => arcTaylor_weights n • x^n) (Real.log (1-x)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [arcTaylor_weights,div_eq_mul_inv,mul_comm]
    using (Real.hasSum_pow_div_log_of_abs_lt_one hx).neg

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

theorem arcTaylor_radius : 1 ≤ (ofScalars A arcTaylor_weights).radius := by
  refine (show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by simp).le.trans ?_
  apply FormalMultilinearSeries.le_radius_of_eventually_le _ 1
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [NNReal.coe_one,one_pow,mul_one]
  refine (ofScalars_norm_le A arcTaylor_weights n hn).trans ?_
  rw [arcTaylor_weights,norm_neg,norm_inv,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)

variable [CompleteSpace A]

theorem arcTaylor_analytic {x : A} (hx : ‖x‖ < 1) :
    AnalyticAt ℝ (ofScalarsSum arcTaylor_weights) x := by
  have hr := arcTaylor_radius (A := A)
  apply ((ofScalars A arcTaylor_weights).hasFPowerSeriesOnBall
    (one_pos.trans_le hr)).analyticAt_of_mem
  apply lt_of_lt_of_le _ hr
  rw [edist_dist,dist_zero_right]
  exact ENNReal.ofReal_lt_one.mpr hx

end QuantumCommon
