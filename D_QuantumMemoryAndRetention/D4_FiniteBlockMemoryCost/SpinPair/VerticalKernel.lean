import Tables

noncomputable section
namespace AiryContour
open MeasureTheory Complex

def point (r t : ℝ) : ℂ := -(r:ℂ) + I * (t:ℂ)

def kernel (r x t : ℝ) : ℂ := Complex.exp (-(point r t ^ 3)/3 + (x:ℂ) * point r t)

theorem exponent (r x t : ℝ) :
    -(point r t ^ 3)/3 + (x:ℂ) * point r t =
      ((r^3/3-r*x-r*t^2 : ℝ):ℂ) + I * ((t^3/3+(x-r^2)*t : ℝ):ℂ) := by
  unfold point
  push_cast
  linear_combination ((r:ℂ)*t^2 - I*t^3/3) * Complex.I_sq

theorem parts_re (u v : ℝ) : ((u:ℂ)+I*(v:ℂ)).re = u := by simp

theorem parts_im (u v : ℝ) : ((u:ℂ)+I*(v:ℂ)).im = v := by simp

theorem kernel_norm (r x t : ℝ) :
    ‖kernel r x t‖ = Real.exp (r^3/3-r*x-r*t^2) := by
  rw [kernel,Complex.norm_exp,exponent,parts_re]

theorem kernel_re (r x t : ℝ) :
    (kernel r x t).re = Real.exp (r^3/3-r*x-r*t^2) * Real.cos (t^3/3+(x-r^2)*t) := by
  rw [kernel,Complex.exp_re,exponent,parts_re,parts_im]

theorem kernel_im (r x t : ℝ) :
    (kernel r x t).im = Real.exp (r^3/3-r*x-r*t^2) * Real.sin (t^3/3+(x-r^2)*t) := by
  rw [kernel,Complex.exp_im,exponent,parts_re,parts_im]

theorem kernel_im_neg (r x t : ℝ) : (kernel r x (-t)).im = -(kernel r x t).im := by
  rw [kernel_im,kernel_im,neg_sq,
    show (-t)^3/3+(x-r^2)*(-t) = -(t^3/3+(x-r^2)*t) by ring,
    Real.sin_neg,mul_neg]

theorem absolute_integrable (r x : ℝ) (hr : 0 < r) :
    Integrable (fun t => ‖kernel r x t‖) volume := by
  have h (t : ℝ) :
      ‖kernel r x t‖ = Real.exp (r^3/3-r*x) * Real.exp (-r*t^2) := by
    rw [kernel_norm,← Real.exp_add,neg_mul,sub_eq_add_neg (r^3/3-r*x)]
  simp_rw [h]
  exact (integrable_exp_neg_mul_sq hr).const_mul _

theorem kernel_integrable (r x : ℝ) (hr : 0 < r) : Integrable (kernel r x) volume := by
  have h : Continuous (kernel r x) := by unfold kernel point; fun_prop
  exact (integrable_norm_iff h.aestronglyMeasurable).mp (absolute_integrable r x hr)

theorem integral_im_zero (r x : ℝ) : (∫ t : ℝ, (kernel r x t).im) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => (kernel r x t).im) volume
  simp only [kernel_im_neg,integral_neg] at h
  linarith

end AiryContour
