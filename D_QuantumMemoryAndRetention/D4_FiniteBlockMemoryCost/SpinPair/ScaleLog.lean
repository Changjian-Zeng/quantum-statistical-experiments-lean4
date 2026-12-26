import AngleSaddle

noncomputable section
namespace AngleScale
open Real AngleContact AngleSaddle

def z (c s r y : ℝ) := √((Y c s r-y)/k c s r)

variable {c s r y : ℝ}

theorem z_pos (h : Interior c s r) (hy : y < Y c s r) : 0 < z c s r y :=
  sqrt_pos.mpr (div_pos (sub_pos.mpr hy) (k_pos h))

theorem z_sq (h : Interior c s r) (hy : y < Y c s r) :
    z c s r y ^ 2 = (Y c s r-y)/k c s r :=
  sq_sqrt (div_nonneg (sub_pos.mpr hy).le (k_pos h).le)

theorem four_lower (v : ℝ) : 2 ≤ √(4+v^2) := by
  have e := sq_sqrt (show 0 ≤ 4+v^2 by positivity)
  nlinarith only [e,sq_nonneg v,sqrt_nonneg (4+v^2)]

theorem four_upper (v : ℝ) : √(4+v^2) ≤ 2+v^2/4 := by
  have e := sq_sqrt (show 0 ≤ 4+v^2 by positivity)
  nlinarith only [e,sq_nonneg v,sq_nonneg (v^2)]

theorem four_linear {v : ℝ} (hv : 0 ≤ v) : √(4+v^2) ≤ 2+v := by
  have e := sq_sqrt (show 0 ≤ 4+v^2 by positivity)
  nlinarith only [e,hv]

theorem log_estimate (v : ℝ) :
    |-log (radical v ^ 2) - v| ≤ v^2/4 := by
  have a := Real.log_le_sub_one_of_pos (radical_pos v)
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr (radical_pos v))
  rw [Real.log_inv,reciprocal] at b
  rw [Real.log_pow,abs_le]
  norm_num
  unfold radical at *
  constructor <;> linarith [four_upper v]

theorem step_error (c s r y : ℝ) : |step c s r y - z c s r y| ≤ z c s r y ^ 2/4 :=
  log_estimate (z c s r y)

theorem scale_error (h : Interior c s r) (hy : y < Y c s r) :
    1 - scale c s r y ≤ z c s r y := by
  change 1 - radical (z c s r y) ^ 2 ≤ z c s r y
  rw [radical_eq]
  exact mul_le_of_le_one_right (z_pos h hy).le (radical_lt_one (z_pos h hy)).le

end AngleScale