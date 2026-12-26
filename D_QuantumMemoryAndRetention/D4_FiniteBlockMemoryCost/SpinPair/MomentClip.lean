import MomentMajorant

noncomputable section
namespace AngleMoment
open Real Set Filter Topology MeasureTheory AngleContact AngleCubic

def weighted (c s R H x y u : ℝ) (A : ℝ → ℂ) (t : ℝ) :=
  (A (t/u) * Complex.exp (delta c s R H x y t)).re

def integral (c s R H x y u θ : ℝ) (A : ℝ → ℂ) :=
  (2*π*u)⁻¹ * ∫ t in -θ..θ, weighted c s R H x y u A t

def clipped (c s R H x y u θ : ℝ) (A : ℝ → ℂ) (v : ℝ) :=
  (Ioc (-θ) θ).indicator (weighted c s R H x y u A) (u*v)

variable {c s R H x y u θ v C : ℝ} {A : ℝ → ℂ} {d : ℕ}

theorem clipped_eq (hu : 0 < u) (hv : u*v ∈ Ioc (-θ) θ) :
    clipped c s R H x y u θ A v = (A v * Complex.exp (delta c s R H x y (u*v))).re := by
  rw [clipped,indicator_of_mem hv,weighted,mul_div_cancel_left₀ v hu.ne']

theorem clipped_measurable (meas : Measurable A) :
    Measurable (clipped c s R H x y u θ A) := by
  have m : Measurable (weighted c s R H x y u A) := by
    unfold weighted delta AngleLocal.phase AngleLocal.leftArg AngleLocal.rightArg
      AngleCircle.position
    fun_prop
  exact (m.indicator measurableSet_Ioc).comp (show Measurable (fun v => u*v) by fun_prop)

theorem clipped_bound (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (hu : 0 < u) (small : θ < π/2) (curv : 1 ≤ H*d₂ c s y R*u^2)
    (bound : ∀ w : ℝ, |u*w| ≤ θ → ‖A w‖ ≤ C*(1+|w|)^d) (x v : ℝ) :
    ‖clipped c s R H x y u θ A v‖ ≤ majorant C d v := by
  by_cases h : u*v ∈ Ioc (-θ) θ
  · have hv := abs_le.mpr ⟨h.1.le,h.2⟩
    have b := norm_scaled e hh lo up curv (hv.trans_lt small) x
    rw [clipped_eq hu h,Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,majorant,← mul_assoc]
    have a := (bound v hv).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    exact mul_le_mul a b (norm_nonneg _) (by positivity)
  rw [clipped,indicator_of_notMem h,norm_zero,majorant,AngleVertical.majorant]
  positivity

theorem change_variable (hu : 0 < u) (ha : 0 ≤ θ) (c s R H x y : ℝ) (A : ℝ → ℂ) :
    (2*π)⁻¹ * (∫ v, clipped c s R H x y u θ A v) = integral c s R H x y u θ A := by
  unfold clipped
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hu),smul_eq_mul,
    integral_indicator measurableSet_Ioc,integral,intervalIntegral.integral_of_le (neg_le_self ha)]
  ring

end AngleMoment