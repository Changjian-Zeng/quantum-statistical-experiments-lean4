import AngleCenter
import AngleCubic

noncomputable section
namespace AngleNormalize
open Real AngleContact AngleEntropy AngleLocal AngleCubic

def centeredIntegral (c s W H x y t θ : ℝ) :=
  (2*π*t)⁻¹ * ∫ v in -θ..θ, (Complex.exp (delta c s W H x y v)).re

variable {c s W r H x y t : ℝ}

theorem real_factor (e : Interior c s W) (H x y v : ℝ) :
    (density c s W H (H*x) (H*y) v).re =
      exp (H*AngleContact.phase c s x y (log W)) * (Complex.exp (delta c s W H x y v)).re := by
  have h : AngleLocal.phase c s W H (H*x) (H*y) v =
      ((H*AngleContact.phase c s x y (log W):ℝ):ℂ) + delta c s W H x y v := by
    rw [delta,AngleJets.phase_zero e]
    ring
  rw [density,h,Complex.exp_add,← Complex.ofReal_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem radial_factor (e : Interior c s W) (hh : 0 < H)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (θ : ℝ) :
    model c s W H (H*x) (H*y) θ =
      amplitude H x y * exp (H*normalized c s x y (log W)) *
        ((2*π)⁻¹ * ∫ v in -θ..θ, (Complex.exp (delta c s W H x y v)).re) := by
  have h := model_exp hh (mul_pos hh hx.1) (mul_lt_of_lt_one_right hh hx.2)
    (mul_pos hh hy.1) (mul_lt_of_lt_one_right hh hy.2)
  rw [mul_div_cancel_left₀ _ hh.ne',mul_div_cancel_left₀ _ hh.ne'] at h
  have k : H*normalized c s x y (log W) =
      H*(AngleEntropy.entropy y - AngleEntropy.entropy x)/2 +
      H*AngleContact.phase c s x y (log W) := by
    unfold normalized AngleContact.entropy AngleEntropy.entropy
    ring
  simp_rw [model,localArc,real_factor e]
  rw [intervalIntegral.integral_const_mul,h,k,exp_add]
  ring

theorem shifted (e : Interior c s r) (ht : 0 < t) : Interior c s (r*exp (-t)) :=
  AngleSaddle.inside e (exp_pos _) (AngleTurning.shift_lt ht)

theorem model_ratio (e : Interior c s r) (hh : 0 < H) (ht : 0 < t)
    (hy : 0 < y ∧ y < 1) (θ : ℝ) :
    model c s (r*exp (-t)) H (H*X r) (H*y) θ / (amplitude H (X r) y * t) =
      exp (H*normalized c s (X r) y (log r-t)) *
        centeredIntegral c s (r*exp (-t)) H (X r) y t θ := by
  have hx := X_range e.radius
  have a := amplitude_pos H hx.1 hx.2 hy.1 hy.2
  rw [radial_factor (shifted e ht) hh hx hy,
    log_mul e.radius.ne' (exp_pos _).ne',log_exp,← sub_eq_add_neg,centeredIntegral]
  field_simp

end AngleNormalize