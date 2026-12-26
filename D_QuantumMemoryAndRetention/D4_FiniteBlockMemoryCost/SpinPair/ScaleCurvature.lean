import ScaleRatio

noncomputable section
namespace AngleScale
open Real AngleContact AngleSaddle

variable {c s r y : ℝ}

theorem exact_D (h : Interior c s r) (hy : y < Y c s r) :
    D c s r (scale c s r y) =
    k c s r * B c s (r*scale c s r y) * z c s r y * √(4+z c s r y ^ 2) := by
  rw [z_sq h hy]
  exact curvature_radical h (sub_pos.mpr hy).le

theorem D_upper_error (h : Interior c s r) (hy : y < Y c s r) :
    D c s r (scale c s r y) - 2*k c s r*B c s r*z c s r y ≤ k c s r*B c s r*z c s r y ^ 2 := by
  have a := k_pos h
  have b := B_pos h
  have t := z_pos h hy
  have m := B_pos (inside h (scale_pos _ _ _ _) (scale_lt_one h hy))
  have e := B_decrease h (scale_pos _ _ _ _) (scale_lt_one h hy)
  rw [exact_D h hy]
  have p := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e a.le) t.le)
    (four_linear t.le) (sqrt_nonneg _) (by positivity)
  linarith only [p]

theorem D_lower_error (h : Interior c s r) (hy : y < Y c s r) :
    2*k c s r*B c s r*z c s r y - D c s r (scale c s r y) ≤
      2*(1+beta c s r)*k c s r*B c s r*z c s r y ^ 2 := by
  have a := k_pos h
  have t := z_pos h hy
  have m := B_pos (inside h (scale_pos _ _ _ _) (scale_lt_one h hy))
  rw [exact_D h hy]
  have p := mul_le_mul_of_nonneg_left (four_lower (z c s r y))
    (show 0 ≤ k c s r * B c s (r*scale c s r y) * z c s r y by positivity)
  have q' := mul_le_mul_of_nonneg_right (B_error h hy)
    (show 0 ≤ 2*k c s r*z c s r y by positivity)
  linarith only [p,q']

theorem D_error (h : Interior c s r) (hy : y < Y c s r) :
    |D c s r (scale c s r y) - 2*k c s r*B c s r*z c s r y| ≤
      2*(1+beta c s r)*k c s r*B c s r*z c s r y ^ 2 := by
  have a := k_pos h
  have b := B_pos h
  have p := beta_pos h
  rw [abs_le]
  constructor
  · linarith only [D_lower_error h hy]
  apply (D_upper_error h hy).trans
  have g : 1 ≤ 2*(1+beta c s r) := by linarith only [p]
  linarith only [mul_le_mul_of_nonneg_right g
    (show 0 ≤ k c s r*B c s r*z c s r y ^ 2 by positivity)]

theorem D_lower (h : Interior c s r) (hy : y < Y c s r)
    (ht : 2*(1+beta c s r)*z c s r y ≤ 1) :
    k c s r*B c s r*z c s r y ≤ D c s r (scale c s r y) := by
  have p := mul_pos (mul_pos (k_pos h) (B_pos h)) (z_pos h hy)
  linarith only [D_lower_error h hy,mul_le_mul_of_nonneg_right ht p.le]

theorem D_upper (h : Interior c s r) (hy : y < Y c s r)
    (ht : z c s r y ≤ 1) :
    D c s r (scale c s r y) ≤ 3*k c s r*B c s r*z c s r y := by
  have p := mul_pos (mul_pos (k_pos h) (B_pos h)) (z_pos h hy)
  linarith only [D_upper_error h hy,mul_le_mul_of_nonneg_right ht p.le]

end AngleScale