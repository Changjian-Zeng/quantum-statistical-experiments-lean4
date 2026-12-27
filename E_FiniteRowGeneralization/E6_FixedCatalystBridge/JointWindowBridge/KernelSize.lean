import BoundaryBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace LieMemory
open Real MeasureTheory
open scoped Real
variable {x τ t : ℝ}

def leftKernel (x t : ℝ) :=
  sin (π * x) / (2 * (cosh (π * t) - cos (π * x)))

def kernelSize := π^2 * (2 * exp (π^2/2) + 1)

theorem kernelSize_positive : 0 < kernelSize := by unfold kernelSize; positivity

theorem sin_left (hx : 0 < x) (hx' : 2*x ≤ 1) :
    2*x ≤ sin (π*x) := by
  simpa only [show π/2 * (2*x) = π*x by ring] using le_sin_mul (by positivity) hx'

theorem kernel_denominator (hx : 0 < x) (hx' : 2*x ≤ 1) (t : ℝ) :
    0 < cosh (π*t) - cos (π*x) := by
  have a : 0 < sin (π*x) := by linarith [sin_left hx hx']
  have b : cos (π*x) < 1 := by nlinarith [sin_sq_add_cos_sq (π*x)]
  linarith [one_le_cosh (π*t)]

theorem kernel_nonneg (hx : 0 < x) (hx' : 2*x ≤ 1) (t : ℝ) :
    0 ≤ leftKernel x t :=
  div_nonneg (by linarith [sin_left hx hx'])
    (mul_nonneg (by norm_num) (kernel_denominator hx hx' t).le)

theorem cosh_bound {u : ℝ} (hu : u^2 ≤ π^2) :
    cosh u ≤ 1 + u^2/2 * exp (π^2/2) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(u^2/2))) (exp_pos (u^2/2)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  have b := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show u^2/2 ≤ π^2/2 by linarith)) (by positivity : 0 ≤ u^2/2)
  linarith [cosh_le_exp_half_sq u]

theorem kernel_upper (hx : 0 < x) (hx' : x ≤ τ) (hτ : 2*τ ≤ 1)
    (ht : t ∈ Set.Icc τ (2*τ)) :
    cosh (π*t) - cos (π*x) ≤ kernelSize * τ^2 := by
  have h1 : (π*t)^2 ≤ π^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith [ht.1,ht.2])
  have h2 : (π*t)^2 ≤ π^2 * (2*τ)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [ht.1,ht.2]) (by positivity)
  have h3 : (π*x)^2 ≤ π^2 * τ^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  unfold kernelSize
  linarith [cosh_bound h1,one_sub_sq_div_two_le_cos (x := π*x),
    mul_le_mul_of_nonneg_right h2 (exp_pos (π^2/2)).le,
    show 0 ≤ π^2*τ^2 by positivity]

theorem kernel_lower (hx : 0 < x) (hx' : x ≤ τ) (hτ : 2*τ ≤ 1)
    (ht : t ∈ Set.Icc τ (2*τ)) :
    x ≤ (kernelSize * τ^2) * leftKernel x t := by
  have a : 2*x ≤ 1 := by linarith
  have b := kernel_denominator hx a t
  rw [leftKernel,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = (cosh (π*t) - cos (π*x)) * (2*x) := by ring
    _ ≤ _ := mul_le_mul (kernel_upper hx hx' hτ ht) (sin_left hx a)
      (by positivity) (b.le.trans (kernel_upper hx hx' hτ ht))

end LieMemory
