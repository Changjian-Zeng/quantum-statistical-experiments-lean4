import QuantumCommon.PhaseIntegral

noncomputable section
namespace QuantumCommon
open Real

private theorem phase_sq (a b t : ℝ) :
    ‖(a:ℂ) + b * Complex.exp (Complex.I * t)‖ ^ 2 =
      (a+b)^2 - 2*a*b*(1-cos t) := by
  let z := Complex.exp (Complex.I * t)
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal t
  have hr : z.re = cos t := by simp [z, Complex.exp_re]
  have hi := Complex.sq_norm_sub_sq_re z
  rw [hz, hr] at hi
  have h := Complex.sq_norm_sub_sq_re ((a:ℂ) + b*z)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, hr, zero_mul, sub_zero, add_zero, zero_add] at h
  change ‖(a:ℂ) + b*z‖ ^ 2 = _
  linear_combination h - b^2 * hi

private theorem phase_factor {a b : ℝ} (ha : 0 < a+b) (t : ℝ) (k : ℕ) :
    ‖(a:ℂ) + b * Complex.exp (Complex.I * t)‖ ^ k ≤
      (a+b)^k * exp (k * (-(a*b)/(a+b)^2*(1-cos t))) := by
  let x := -(a*b)/(a+b)^2*(1-cos t)
  rw [exp_nat_mul, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [phase_sq, mul_pow, ← exp_nat_mul, Nat.cast_ofNat]
  calc
    _ = (a+b)^2 * (2*x + 1) := by
      unfold x
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (sq_nonneg _)

def phaseCurvature (c s r : ℝ) (h j : ℕ) : ℝ :=
  c*s*r * (((h-j:ℕ):ℝ)/(c+s*r)^2 - j/(s-c*r)^2)

def phaseHeight (c s r : ℝ) (h j : ℕ) : ℝ :=
  (c+s*r)^(h-j) * (s-c*r)^j

theorem phase_modulus {c s r : ℝ} (h j i : ℕ)
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) (t : ℝ) :
    ‖phaseProduct c s r h j i t‖ ≤
      phaseHeight c s r h j * exp (-phaseCurvature c s r h j * (1-cos t)) := by
  have h₁ := phase_factor ha t (h-j)
  have h₂ := phase_factor (b := -(c*r)) (a := s) (by linarith) t j
  rw [Complex.ofReal_mul, mul_assoc] at h₁
  rw [Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_assoc, ← sub_eq_add_neg,
    ← sub_eq_add_neg] at h₂
  have ht : ‖Complex.exp (-(i:ℂ) * (Complex.I * t))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  unfold phaseProduct
  rw [norm_mul, ht, mul_one, norm_mul, norm_pow, norm_pow]
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add]
  unfold phaseHeight phaseCurvature
  congr 2
  ring

end QuantumCommon
