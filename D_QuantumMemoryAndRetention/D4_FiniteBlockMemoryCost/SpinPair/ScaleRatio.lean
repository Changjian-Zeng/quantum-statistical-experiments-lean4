import ScaleLog

noncomputable section
namespace AngleScale
open Real AngleContact AngleSaddle

variable {c s r u y : ℝ}

theorem alpha_range (h : Interior c s r) : 0 < alpha c s r ∧ alpha c s r < 1 := by
  exact ⟨div_pos (mul_pos h.right h.radius) h.plus,
    (div_lt_one h.plus).mpr (lt_add_of_pos_left _ h.left)⟩

theorem beta_pos (h : Interior c s r) : 0 < beta c s r :=
  div_pos (mul_pos h.left h.radius) h.minus

theorem plus_ratio (h : Interior c s r) (u : ℝ) :
    (1-alpha c s r*(1-u))*(c+s*r) = c+s*(r*u) := by
  rw [sub_mul,mul_right_comm (alpha c s r),alpha,div_mul_cancel₀ _ h.plus.ne']
  ring

theorem minus_ratio (h : Interior c s r) (u : ℝ) :
    (1+beta c s r*(1-u))*(s-c*r) = s-c*(r*u) := by
  rw [add_mul,mul_right_comm (beta c s r),beta,div_mul_cancel₀ _ h.minus.ne']
  ring

theorem B_transfer (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) :
    B c s (r*u) * ((1-alpha c s r*(1-u))*(1+beta c s r*(1-u))) = B c s r * u := by
  have a := inside h hu hu'
  apply mul_right_cancel₀ (mul_pos h.plus h.minus).ne'
  rw [mul_assoc (B c s (r*u)),mul_mul_mul_comm (1-alpha c s r*(1-u)),
    plus_ratio h,minus_ratio h,mul_right_comm (B c s r)]
  rw [B,B,div_mul_cancel₀ _ (mul_pos a.plus a.minus).ne',
    div_mul_cancel₀ _ (mul_pos h.plus h.minus).ne']

theorem B_decrease (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) :
    B c s (r*u) ≤ B c s r := by
  have p := B_pos (inside h hu hu')
  have t := sub_pos.mpr hu'
  have a : u ≤ 1-alpha c s r*(1-u) := by
    linarith only [mul_le_of_le_one_left t.le (alpha_range h).2.le]
  have b : 1 ≤ 1+beta c s r*(1-u) := le_add_of_nonneg_right (mul_pos (beta_pos h) t).le
  apply le_of_mul_le_mul_right _ hu
  rw [← B_transfer h hu hu']
  exact mul_le_mul_of_nonneg_left (a.trans (le_mul_of_one_le_right (hu.le.trans a) b)) p.le

theorem B_defect (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) :
    B c s r - B c s (r*u) ≤ (1+beta c s r)*B c s r*(1-u) := by
  have p := B_pos (inside h hu hu')
  have t := sub_pos.mpr hu'
  have b := mul_pos (beta_pos h) t
  have g : B c s r*u ≤ B c s (r*u)*(1+beta c s r*(1-u)) := by
    rw [← B_transfer h hu hu']
    apply mul_le_mul_of_nonneg_left _ p.le
    exact mul_le_of_le_one_left (by positivity)
      (sub_le_self _ (mul_pos (alpha_range h).1 t).le)
  linarith only [g,mul_le_mul_of_nonneg_right (B_decrease h hu hu') b.le]

theorem B_error (h : Interior c s r) (hy : y < Y c s r) :
    B c s r - B c s (r*scale c s r y) ≤ (1+beta c s r)*B c s r*z c s r y := by
  have p := beta_pos h
  have b := B_pos h
  exact (B_defect h (scale_pos _ _ _ _) (scale_lt_one h hy)).trans
    (mul_le_mul_of_nonneg_left (scale_error h hy) (by positivity))

end AngleScale