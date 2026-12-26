import RealArcDecay

noncomputable section
namespace AngleReal
open Real Set Filter Topology MeasureTheory AngleContact AngleCubic

def profile (c s R H x y t : ℝ) := (Complex.exp (delta c s R H x y t)).re

def truncated (c s R H x y a : ℝ) : ℝ → ℝ :=
  (Ioc (-a) a).indicator (profile c s R H x y)

def clipped (c s R H x y u a v : ℝ) := truncated c s R H x y a (u*v)

def integral (c s R H x y u a : ℝ) :=
  (2*π*u)⁻¹ * ∫ t in -a..a, profile c s R H x y t

variable {c s R H x y u a : ℝ}

theorem clipped_measurable (c s R H x y u a : ℝ) :
    Measurable (clipped c s R H x y u a) := by
  have m : Measurable (profile c s R H x y) := by
    unfold profile delta AngleLocal.phase AngleLocal.leftArg AngleLocal.rightArg
      AngleCircle.position
    fun_prop
  exact (m.indicator measurableSet_Ioc).comp (show Measurable (fun v => u*v) by fun_prop)

theorem clipped_bound (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (small : a < π/2) (curv : 1 ≤ H*d₂ c s y R*u^2) (x v : ℝ) :
    ‖clipped c s R H x y u a v‖ ≤ AngleVertical.majorant v := by
  by_cases h : u*v ∈ Ioc (-a) a
  · rw [clipped,truncated,indicator_of_mem h]
    exact scaled_decay e hh lo up curv ((abs_le.mpr ⟨h.1.le,h.2⟩).trans_lt small) x
  rw [clipped,truncated,indicator_of_notMem h,norm_zero]
  exact (Real.exp_pos _).le

theorem change_variable (positive : 0 < u) (ha : 0 ≤ a) (c s R H x y : ℝ) :
    (2*π)⁻¹ * (∫ v, clipped c s R H x y u a v) = integral c s R H x y u a := by
  have e : (∫ v, clipped c s R H x y u a v) = u⁻¹ * ∫ t, truncated c s R H x y a t := by
    unfold clipped
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr positive),smul_eq_mul]
  rw [e,truncated,integral_indicator measurableSet_Ioc,integral,
    intervalIntegral.integral_of_le (neg_le_self ha)]
  ring

end AngleReal