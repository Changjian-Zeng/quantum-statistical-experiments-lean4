import QuantumCommon.DriftRegion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
namespace QuantumCommon
open Real

def driftLift (T H : ℝ) := T * H ^ ((2:ℝ)/3)

theorem drift_lift {T H : ℝ} (hT : 0 ≤ T) (hH : 0 < H) :
    0 ≤ driftLift T H ∧ T*√T*H = driftLift T H*√(driftLift T H) := by
  unfold driftLift
  refine ⟨by positivity,?_⟩
  rw [Real.sqrt_mul hT, mul_mul_mul_comm, Real.sqrt_eq_rpow (H ^ ((2:ℝ)/3)),
    ← Real.rpow_mul hH.le,← Real.rpow_add hH,
    show (2:ℝ)/3 + (2/3)*(1/2) = 1 by norm_num, Real.rpow_one]

theorem drift_lift_smooth {X : ℝ × ℝ × ℝ} {T H : ℝ × ℝ × ℝ → ℝ}
    (hT : ContDiffAt ℝ 2 T X) (hH : ContDiffAt ℝ 2 H X) (hp : 0 < H X) :
    ContDiffAt ℝ 2 (fun x => driftLift (T x) (H x)) X := by
  unfold driftLift
  have he : ContDiffAt ℝ 2 (fun x => exp (log (H x)*((2:ℝ)/3))) X :=
    ((hH.log hp.ne').mul contDiffAt_const).exp
  apply (hT.mul he).congr_of_eventuallyEq
  filter_upwards [hH.continuousAt.eventually (lt_mem_nhds hp)] with x hx
  exact congrArg (fun y => T x * y) (Real.rpow_def_of_pos hx _)

end QuantumCommon
