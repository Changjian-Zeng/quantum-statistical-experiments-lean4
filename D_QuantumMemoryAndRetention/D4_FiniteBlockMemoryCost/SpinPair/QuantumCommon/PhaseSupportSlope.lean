import QuantumCommon.PhaseSupportEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace QuantumCommon
open Real

def phaseRadialSlope (c s x y t : ℝ) : ℝ :=
  x/t - (1-y)*s/(c+s*t) + y*c/(s-c*t)

variable {c s a x y r t : ℝ}

theorem phase_radial_slope (ht : 0 < t) (h₁ : 0 < c+s*t) (h₂ : 0 < s-c*t) :
    HasDerivAt (phaseRadial c s x y) (phaseRadialSlope c s x y t) t := by
  have hf := hasDerivAt_id' t
  have h := ((((hf.log ht.ne').const_mul x).sub
    ((((hf.const_mul s).const_add c).log h₁.ne').const_mul (1-y))).sub
    ((((hf.const_mul c).const_sub s).log h₂.ne').const_mul y)).sub_const
      ((phaseEntropy y - phaseEntropy x)/2)
  convert h using 1
  · rfl
  · unfold phaseRadialSlope
    ring

private theorem phase_radial_numerator (hu : c^2+s^2=1)
    (ht : 0 < t) (h₁ : 0 < c+s*t) (h₂ : 0 < s-c*t) :
    phaseRadialSlope c s x y t * (s-c*t) * (c+s*t) * t =
      c*s*(1-x)*t^2 - (s^2-y-(s^2-c^2)*x)*t + c*s*x := by
  rw [phaseRadialSlope, add_mul, div_mul_cancel₀ _ h₂.ne', add_mul,
    mul_right_comm (_ - _), sub_mul, div_mul_cancel₀ _ h₁.ne',
    add_mul, mul_right_comm (_ - _), sub_mul, mul_right_comm (x / t),
    div_mul_cancel₀ _ ht.ne']
  linear_combination y*t*hu

theorem phase_radial_factor (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a) (ht : 0 < t) (h₂ : 0 < s-c*t) :
    let r := phaseRoot c s x y
    phaseRadialSlope c s x y t * (s-c*t) * (c+s*t) * t * r =
      (r-t)*c*s*(x-r*t*(1-x)) := by
  intro r
  rw [phase_radial_numerator hu ht (by positivity) h₂]
  unfold r
  linear_combination t * (phase_root_equations hc hs ha hp).1

theorem phase_radial_sign (hc : 0 < c) (hs : 0 < s) (hu : c^2+s^2=1) (ha : 0 < a)
    (hp : (x,y) ∈ phaseRegion c s a) (ht : 0 < t) (h₂ : 0 < s-c*t)
    (hr : t ≤ √(x/(1-x))) :
    let r := phaseRoot c s x y
    (t ≤ r → 0 ≤ phaseRadialSlope c s x y t) ∧
    (r ≤ t → phaseRadialSlope c s x y t ≤ 0) := by
  intro r
  obtain ⟨hx,hx',_,_⟩ := phase_region_interior ha hp
  have hr' : 0 < r := (phase_region_root hc hs ha hp).2.2.1
  have he := (phase_root_equations hc hs ha hp).2
  have hp' : r^2*(1-x) ≤ x := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (he.symm ▸ (by unfold r at hr'; positivity)) (mul_pos hc hs))
  have hr₀ : r ≤ √(x/(1-x)) := le_sqrt_of_sq_le ((le_div_iff₀ hx').mpr hp')
  have h₃ : 0 ≤ x-r*t*(1-x) := by
    apply sub_nonneg.mpr
    rw [← le_div_iff₀ hx']
    exact (mul_le_mul hr₀ hr ht.le (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (div_pos hx hx').le)
  have hq := phase_radial_factor hc hs hu ha hp ht h₂
  have hpos : 0 < (s-c*t)*(c+s*t)*t*r := by positivity
  constructor
  · intro h
    apply nonneg_of_mul_nonneg_left _ hpos
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hc.le) hs.le) h₃
  · intro h
    apply nonpos_of_mul_nonpos_left _ hpos
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hq]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hc.le) hs.le) h₃

end QuantumCommon
