import QuantumCommon.PulseReturnPair
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def pulseRotation (H : PulseSpace ι κ) (s : ℝ) :=
  NormedSpace.exp (((s:ℂ)*Complex.I/2) • H)

theorem pulse_rotation_zero (H : PulseSpace ι κ) : pulseRotation H 0 = 1 := by
  simp [pulseRotation,NormedSpace.exp_zero]

theorem pulse_rotation_add (H : PulseSpace ι κ) (s t : ℝ) :
    pulseRotation H (s+t) = pulseRotation H s * pulseRotation H t := by
  unfold pulseRotation
  rw [Complex.ofReal_add,add_mul,add_div,add_smul]
  let := NormedAlgebra.restrictScalars ℚ ℂ (PulseSpace ι κ)
  exact NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left _).smul_right _)

theorem pulse_rotation_adjoint {H : PulseSpace ι κ} (hH : star H = H) (s : ℝ) :
    star (pulseRotation H s) = pulseRotation (-H) s := by
  unfold pulseRotation
  rw [NormedSpace.star_exp,star_smul,hH]
  simp [neg_div]

theorem pulse_rotation_star {H : PulseSpace ι κ} (hH : star H = H) (s : ℝ) :
    star (pulseRotation H s) * pulseRotation H s = 1 := by
  have h : pulseRotation (-H) s = pulseRotation H (-s) := by
    simp [pulseRotation,neg_div]
  rw [pulse_rotation_adjoint hH,h,← pulse_rotation_add,neg_add_cancel,pulse_rotation_zero]

theorem pulse_rotation_deriv (H : PulseSpace ι κ) :
    HasDerivAt (pulseRotation H) ((Complex.I/2) • H) (0:ℝ) := by
  have he : pulseRotation H =
      fun t : ℝ => NormedSpace.exp (t • ((Complex.I/2) • H)) := by
    funext t
    rw [pulseRotation,← smul_assoc,Complex.real_smul,mul_div_assoc]
  rw [he]
  simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using
    hasDerivAt_exp_smul_const ((Complex.I/2) • H) (0:ℝ)

end QuantumCommon
