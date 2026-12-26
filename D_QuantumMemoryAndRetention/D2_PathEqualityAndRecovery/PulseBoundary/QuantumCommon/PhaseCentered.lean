import QuantumCommon.PhaseModulus
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace QuantumCommon
open Real
open Complex (I)

def phaseCenter (x t : ℝ) : ℂ :=
  ((x*(1-x)*t^2 / 2:ℝ):ℂ) - x * (I * t)

def phaseTilt (x t : ℝ) : ℂ :=
  (1 + x * (Complex.exp (I * t) - 1)) * Complex.exp (phaseCenter x t)

def phaseCubic (x : ℝ) : ℝ :=
  |x*(1-x)| * (1+2*|x|) * exp (1/2)

private def tiltDerivative (x t : ℝ) : ℂ :=
  ((x*(1-x):ℝ):ℂ) *
    (I * (Complex.exp (I * t) - 1 - I*t) + x*t*(Complex.exp (I * t)-1)) *
    Complex.exp (phaseCenter x t)

private theorem tilt_derivative (x t : ℝ) :
    HasDerivAt (phaseTilt x) (tiltDerivative x t) t := by
  have ht : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
  have hz := (ht.const_mul I).cexp
  have he : HasDerivAt (phaseCenter x) (((x*(1-x):ℝ):ℂ)*t - x*I) t := by
    have h := (((ht.pow 2).const_mul ((x*(1-x):ℝ):ℂ)).div_const 2).sub
      ((ht.const_mul I).const_mul (x:ℂ))
    convert h using 1
    · ext u
      simp [phaseCenter]
    · norm_num
      ring
  have h := ((((hz.sub_const 1).const_mul (x:ℂ)).const_add 1).mul he.cexp)
  convert h using 1
  · rfl
  unfold tiltDerivative
  push_cast
  linear_combination -(x:ℂ)*(1-x)*t*Complex.exp (phaseCenter x t)*Complex.I_sq

private theorem tilt_derivative_norm (x t : ℝ) (ht : |t| ≤ 1) :
    ‖tiltDerivative x t‖ ≤ phaseCubic x * |t|^2 := by
  have hn : ‖I * t‖ = |t| := by simp
  have h₁ := Complex.norm_exp_sub_one_sub_id_le (hn.trans_le ht)
  have h₂ := Complex.norm_exp_sub_one_le (hn.trans_le ht)
  rw [hn] at h₁ h₂
  have h₃ : ‖Complex.exp (phaseCenter x t)‖ ≤ exp (1/2) := by
    rw [Complex.norm_exp, exp_le_exp]
    simp [phaseCenter, -Complex.ofReal_pow]
    have ht' : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hx : x*(1-x) ≤ 1 := by nlinarith [sq_nonneg (x-1/2)]
    nlinarith only [ht', mul_le_mul_of_nonneg_right hx (sq_nonneg t)]
  unfold tiltDerivative
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _))
    h₃ (norm_nonneg _) (by positivity)).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))) (abs_nonneg _))
    (exp_pos _).le).trans_eq ?_
  unfold phaseCubic
  ring

theorem phase_tilt_error (x t : ℝ) (ht : |t| ≤ 1) :
    ‖phaseTilt x t - 1‖ ≤ phaseCubic x * |t|^3 := by
  let S := Set.Icc (-|t|) |t|
  have hb (u : ℝ) (hu : u ∈ S) : ‖tiltDerivative x u‖ ≤ phaseCubic x * |t|^2 := by
    have huu : |u| ≤ |t| := abs_le.mpr hu
    exact (tilt_derivative_norm x u (huu.trans ht)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) huu _) (by
        unfold phaseCubic; positivity))
  have h := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (tilt_derivative x u).hasDerivWithinAt) hb
    (abs_le.mp (by simp : |(0:ℝ)| ≤ |t|)) (abs_le.mp (le_refl |t|))
  rw [show phaseTilt x 0 = 1 by simp [phaseTilt, phaseCenter],
    sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_succ] at h
  exact h

end QuantumCommon
