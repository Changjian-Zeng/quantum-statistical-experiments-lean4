import AngleScale

noncomputable section
namespace AngleTurning
open Real AngleContact AngleSaddle AngleScale

variable {c s r u y t : ℝ}

theorem beta_decrease (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) :
    beta c s (r*u) ≤ beta c s r := by
  have a := inside h hu hu'
  rw [beta,beta,div_le_div_iff₀ a.minus h.minus]
  have p := mul_pos (mul_pos (mul_pos h.left h.right) h.radius) (sub_pos.mpr hu')
  linarith only [p]

theorem gain_bound (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) :
    P c s (r*u)+Q c s (r*u) ≤ (1+beta c s r)*B c s r := by
  have a := inside h hu hu'
  have e : 1-alpha c s (r*u)+beta c s (r*u) ≤ 1+beta c s r := by
    linarith only [(alpha_range a).1,beta_decrease h hu hu']
  rw [gain a,mul_comm]
  have b := beta_pos h
  exact mul_le_mul e (B_decrease h hu hu') (B_pos a).le (by positivity)

theorem moved_second (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) (y : ℝ) :
    d₂ c s y (r*u) = D c s r u +
      (P c s (r*u)+Q c s (r*u)) * (Y c s r-y-drop (k c s r) u) := by
  have e : d₁ c s (X r) (Y c s r-drop (k c s r) u) (r*u) = 0 :=
    (stationary_iff h hu hu').mpr (by ring)
  rw [← moved_curvature h hu hu' e,d₂,d₂]
  ring

theorem shift_lt (ht : 0 < t) : exp (-t) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)

theorem shift_le (t : ℝ) : 1-exp (-t) ≤ t := by
  linarith only [Real.add_one_le_exp (-t)]

theorem shift_half (ht : t ≤ 1/2) : 1/2 ≤ exp (-t) := by
  linarith only [ht,shift_le t]

theorem shift_gap (ht : 0 < t) : 2*t-t^2 ≤ (1-exp (-t)^2)/exp (-t) := by
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (exp_pos (-t)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at a
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) ht.le
  have e : (1-exp (-t)^2)/exp (-t) = exp t - exp (-t) := by
    apply (div_eq_iff (exp_pos _).ne').mpr
    rw [sub_mul,← exp_add,add_neg_cancel,exp_zero,sq]
  rw [e]
  linarith only [a,b,Real.add_one_le_exp t]

theorem shift_drop (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2) :
    drop (k c s r) (exp (-t)) ≤ 2*k c s r*t^2 := by
  have p := k_pos h
  have a : (1-exp (-t))^2 ≤ t^2 :=
    pow_le_pow_left₀ (sub_pos.mpr (shift_lt ht)).le (shift_le t) 2
  rw [drop,div_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left a p.le,
    mul_le_mul_of_nonneg_left (shift_half ht') (show 0 ≤ 2*k c s r*t^2 by positivity)]

end AngleTurning