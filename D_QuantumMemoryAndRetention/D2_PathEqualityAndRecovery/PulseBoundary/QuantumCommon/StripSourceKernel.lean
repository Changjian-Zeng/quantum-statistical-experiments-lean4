import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace QuantumCommon
open Real FormalMultilinearSeries

def stripCoefficient (n : ℕ) : ℝ := 2/((2*n+1)*(2*n+3))

def stripKernel (z : ℝ) : ℝ := ofScalarsSum stripCoefficient z

theorem strip_kernel_series (z : ℝ) :
    stripKernel z = ∑' n : ℕ, stripCoefficient n * z^n := by
  rw [stripKernel,ofScalars_sum_eq]
  rfl

theorem strip_kernel_value : stripKernel 0 = 2/3 := by
  rw [strip_kernel_series,tsum_eq_single 0]
  · norm_num [stripCoefficient]
  intro n hn
  rw [zero_pow hn,mul_zero]

theorem strip_coefficient_bound (n : ℕ) : ‖stripCoefficient n‖ ≤ 1 := by
  rw [Real.norm_eq_abs,stripCoefficient,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem strip_kernel_analytic : AnalyticAt ℝ stripKernel 0 := by
  let P := ofScalars ℝ stripCoefficient
  have hr : 1 ≤ P.radius := by
    have h₀ := P.le_radius_of_bound (r:=1) 1 (fun n => by
      simpa only [P,ofScalars_norm,NNReal.coe_one,one_pow,mul_one] using strip_coefficient_bound n)
    simpa using h₀
  exact (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticAt

theorem strip_kernel_smooth : ContDiffAt ℝ 2 stripKernel 0 :=
  strip_kernel_analytic.contDiffAt

end QuantumCommon
