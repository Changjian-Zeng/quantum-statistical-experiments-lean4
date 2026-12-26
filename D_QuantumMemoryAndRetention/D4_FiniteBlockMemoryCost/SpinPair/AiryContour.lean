import VerticalKernel

noncomputable section
namespace AiryContour
open MeasureTheory Complex

def value (r x : ℝ) : ℂ := ((2:ℂ) * Real.pi)⁻¹ *
  ∫ t : ℝ, Complex.exp (-((-(r:ℂ) + I*t)^3)/3 + (x:ℂ)*(-(r:ℂ) + I*t))

theorem integrated_im (r x : ℝ) (hr : 0 < r) : (∫ t, kernel r x t).im = 0 := by
  exact (integral_im (kernel_integrable r x hr)).symm.trans (integral_im_zero r x)

theorem integrated_re (r x : ℝ) (hr : 0 < r) :
    (∫ t, kernel r x t).re = ∫ t : ℝ, Real.exp (r^3/3-r*x-r*t^2)*Real.cos (t^3/3+(x-r^2)*t) := by
  have e : (∫ t, kernel r x t).re = ∫ t, (kernel r x t).re :=
    (integral_re (kernel_integrable r x hr)).symm
  simp_rw [e,kernel_re]

theorem cosine_integrable (r x : ℝ) (hr : 0 < r) :
    Integrable (fun t : ℝ => Real.exp (r^3/3-r*x-r*t^2)*Real.cos (t^3/3+(x-r^2)*t)) volume := by
  simp_rw [← kernel_re]
  exact (kernel_integrable r x hr).re

theorem value_real (r x : ℝ) (hr : 0 < r) :
    value r x = (((2*Real.pi)⁻¹ * ∫ t : ℝ, Real.exp (r^3/3-r*x-r*t^2)*
      Real.cos (t^3/3+(x-r^2)*t) : ℝ) : ℂ) := by
  change ((2:ℂ)*Real.pi)⁻¹ * (∫ t, kernel r x t) = _
  rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  apply Complex.ext
  · rw [Complex.ofReal_re,integrated_re r x hr]
  · rw [Complex.ofReal_im,integrated_im r x hr]

theorem value_im (r x : ℝ) (hr : 0 < r) : (value r x).im = 0 := by
  rw [value_real r x hr,Complex.ofReal_im]

end AiryContour
