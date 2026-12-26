import QuantumCommon.PhaseComparisonUniform

noncomputable section
namespace QuantumCommon
open Real

variable {h d D A B t k u f g : ℝ}

theorem phase_near_ratio (hh : 0 < h) (hd : 0 < d) (hk : 0 ≤ k)
    (hB : 0 ≤ B) (hD : D - d ≤ k*t)
    (hm : 1 ≤ h*(√d)^3) (hb : h*√d*t ≤ B) :
    √D ≤ √(1+k*B)*√d := by
  have hm' : 1 ≤ h*√d*d := by
    rw [pow_succ,Real.sq_sqrt hd.le] at hm
    linarith
  have hdt : t ≤ B*d := by
    apply (mul_le_mul_iff_right₀ (show 0 < h*√d by positivity)).mp
    linarith only [hb,mul_le_mul_of_nonneg_left hm' hB]
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by linarith only [hD,mul_le_mul_of_nonneg_left hdt hk])

theorem phase_near_exponent (hh : 0 < h) (hu : 0 ≤ u)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hD : √D ≤ A*√d)
    (hf : g-f ≤ u*√D*t) (hb : h*√d*t ≤ B) :
    -h*f + -(u*A*B) ≤ -h*g := by
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hu) ht
  linarith only [mul_le_mul_of_nonneg_left (hf.trans he) hh.le,
    mul_le_mul_of_nonneg_left hb (mul_nonneg hu hA)]

theorem phase_near_scale (hh : 0 < h) (hD : 0 < D)
    (hA : 0 < A) (hd' : √D ≤ A*√d)
    (hf : -h*f + -(u*A*B) ≤ -h*g) :
    (exp (-(u*A*B)) / √A) * (exp (-h*f) / √(h*√d)) ≤ exp (-h*g) / √(h*√D) := by
  rw [div_mul_div_comm,mul_comm (exp _), ← exp_add, ← Real.sqrt_mul hA.le]
  exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr hf) (by positivity)
    (sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left hd' hh.le]))

theorem phase_far_scale (hh : 0 < h) (hd : 0 < d) (hD : d ≤ D)
    (hf : k*√d*t ≤ g-f) :
    exp (-h*g) / √(h*√D) ≤ exp (-(k*(h*√d*t))) * (exp (-h*f) / √(h*√d)) := by
  rw [← mul_div_assoc, ← exp_add]
  exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hf hh.le])) (by positivity)
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hD) hh.le))

end QuantumCommon
