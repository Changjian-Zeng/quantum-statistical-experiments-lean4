import CenterPhase

noncomputable section
namespace AngleCenter
open Real AngleContact

variable {c s r t y z : ℝ}

theorem relative_nonneg (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    0 ≤ relative y z := by
  have yp := hy.1
  have zp := hz.1
  have ym := sub_pos.mpr hy.2
  have zm := sub_pos.mpr hz.2
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos zp yp)) yp.le
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos zm ym)) ym.le
  rw [← inv_div,log_inv,inv_div,mul_sub,mul_div_cancel₀ _ yp.ne'] at a
  rw [← inv_div,log_inv,inv_div,mul_sub,mul_div_cancel₀ _ ym.ne'] at b
  rw [relative]
  linarith only [a,b]

theorem relative_upper (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    relative y z ≤ (z-y)^2 / (z*(1-z)) := by
  have yp := hy.1
  have zp := hz.1
  have ym := sub_pos.mpr hy.2
  have zm := sub_pos.mpr hz.2
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos yp zp)) yp.le
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ym zm)) ym.le
  exact (add_le_add a b).trans_eq (by field_simp; ring)

theorem normalized_identity (h : Interior c s r) (t y : ℝ) :
    normalized c s (X r) y (log r-t) + B c s r*(Y c s r-y)*t - q c s r*t^3/3 =
      residual c s r y t - relative y (Y c s r)/2 := by
  have a := normalized_value h y
  unfold normalized at *
  rw [residual]
  linarith only [a]

theorem normalized_error (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hy : 0 < y ∧ y < 1) :
    |normalized c s (X r) y (log r-t) + B c s r*(Y c s r-y)*t - q c s r*t^3/3| ≤
      (1+beta c s r)*B c s r*|Y c s r-y| * t^2 + (2+beta c s r)*q c s r*t^4 +
      ((Y c s r-y)^2 / (Y c s r*(1-Y c s r)))/2 := by
  rw [normalized_identity h]
  apply (abs_sub _ _).trans
  apply add_le_add (expansion h ht ht' y)
  rw [abs_of_nonneg (div_nonneg (relative_nonneg hy (Y_range h)) (by norm_num))]
  exact div_le_div_of_nonneg_right (relative_upper hy (Y_range h)) (by positivity)

end AngleCenter