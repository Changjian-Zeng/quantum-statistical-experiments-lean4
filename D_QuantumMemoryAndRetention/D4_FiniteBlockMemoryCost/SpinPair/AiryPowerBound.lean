import AiryEquation

noncomputable section
namespace AngleAffine
open Real MeasureTheory Filter

def Z (v : ℝ) : ℂ := -1 + (v:ℂ)*Complex.I

def kernel (k : ℕ) (a v : ℝ) : ℝ :=
  ((Z v)^k * Complex.exp (-((Z v)^3)/3 + (a:ℂ)*Z v)).re

def moment (k : ℕ) (a : ℝ) := (2*π)⁻¹ * ∫ v : ℝ, kernel k a v

def envelope (k : ℕ) (C v : ℝ) :=
  (2:ℝ)^k*(1+(v^2)^k) * (exp C * exp (-1*v^2))

theorem Z_eq (v : ℝ) : Z v = AiryContour.point 1 v := by
  rw [Z,AiryContour.point,Complex.ofReal_one,mul_comm]

theorem Z_power (k : ℕ) (v : ℝ) : ‖Z v‖^k ≤ (2:ℝ)^k*(1+(v^2)^k) := by
  have a : ‖Z v‖ ≤ 1+|v| := by
    unfold Z
    apply (norm_add_le _ _).trans_eq
    simp
  rcases le_total |v| 1 with b|b
  · have h : ‖Z v‖ ≤ 2 := by linarith only [a,b]
    exact (pow_le_pow_left₀ (norm_nonneg _) h k).trans
      (le_mul_of_one_le_right (by positivity) (by simp; positivity))
  have h : ‖Z v‖ ≤ 2*v^2 := by
    nlinarith only [a,b,sq_abs v,sq_nonneg (1-|v|)]
  apply (pow_le_pow_left₀ (norm_nonneg _) h k).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem kernel_eq (k : ℕ) (a v : ℝ) :
    kernel k a v = ((Z v)^k * AiryContour.kernel 1 a v).re := by
  rw [kernel,Z_eq,AiryContour.kernel]

theorem kernel_bound (k : ℕ) {a C : ℝ} (h : 1/3-a ≤ C) (v : ℝ) :
    ‖kernel k a v‖ ≤ envelope k C v := by
  rw [kernel_eq,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_pow,AiryContour.kernel_norm,envelope]
  apply mul_le_mul (Z_power k v) _ (by positivity) (by positivity)
  rw [← exp_add,exp_le_exp]
  linarith only [h]

theorem envelope_integrable (k : ℕ) (C : ℝ) : Integrable (envelope k C) := by
  have i := integrable_exp_neg_mul_sq (show 0 < (1:ℝ) by norm_num)
  have j : Integrable (fun v : ℝ => (v^2)^k * exp (-1*v^2)) := by
    simpa only [Real.rpow_natCast,pow_mul] using
      integrable_rpow_mul_exp_neg_mul_sq (show 0 < (1:ℝ) by norm_num)
        (s := ((2*k:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (2*k)])
  refine ((i.add j).const_mul ((2:ℝ)^k * exp C)).congr (Eventually.of_forall fun v => ?_)
  simp only [envelope,Pi.add_apply]
  ring

theorem kernel_continuous (k : ℕ) (a : ℝ) : Continuous (kernel k a) := by
  unfold kernel Z
  fun_prop

theorem kernel_integrable (k : ℕ) (a : ℝ) : Integrable (kernel k a) :=
  (envelope_integrable k (1/3-a)).mono' (kernel_continuous k a).aestronglyMeasurable
    (Eventually.of_forall (kernel_bound k le_rfl))

end AngleAffine