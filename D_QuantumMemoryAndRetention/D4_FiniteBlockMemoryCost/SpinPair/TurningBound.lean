import TurningShift

noncomputable section
namespace AngleTurning
open Real AngleContact AngleSaddle AngleScale

def err (c s r C : ℝ) :=
  (1+2*(1+beta c s r))*q c s r + (1+beta c s r)*B c s r*(C+2*k c s r)

variable {c s r y t C : ℝ}

theorem err_pos (h : Interior c s r) (hc : 0 ≤ C) : 0 < err c s r C := by
  have a := beta_pos h
  have b := B_pos h
  have p := k_pos h
  have m := q_pos h
  unfold err
  positivity

theorem D_shift (h : Interior c s r) (ht : 0 < t) :
    2*q c s r*t - (1+2*(1+beta c s r))*q c s r*t^2 ≤ D c s r (exp (-t)) := by
  have p := k_pos h
  have b := B_pos h
  have a := beta_pos h
  have m := B_pos (inside h (exp_pos _) (shift_lt ht))
  have j := (B_defect h (exp_pos _) (shift_lt ht)).trans
    (mul_le_mul_of_nonneg_left (shift_le t) (by positivity))
  have f := mul_le_mul_of_nonneg_left (shift_gap ht) (mul_pos p m).le
  have g := mul_le_mul_of_nonneg_left j (show 0 ≤ 2*k c s r*t by positivity)
  have n := mul_le_mul_of_nonneg_left (B_decrease h (exp_pos _) (shift_lt ht))
    (show 0 ≤ k c s r*t^2 by positivity)
  rw [D,mul_div_assoc,show q c s r = k c s r*B c s r from rfl]
  linarith only [f,g,n]

theorem shift_second (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hc : 0 ≤ C) (hy : -C*t^2 ≤ Y c s r-y) :
    2*q c s r*t - err c s r C*t^2 ≤ d₂ c s y (r*exp (-t)) := by
  have p := k_pos h
  have a := curvature_pos (inside h (exp_pos _) (shift_lt ht))
  have j : drop (k c s r) (exp (-t)) - (Y c s r-y) ≤ (C+2*k c s r)*t^2 := by
    linarith only [hy,shift_drop h ht ht']
  have f := mul_le_mul_of_nonneg_left j a.le
  have g := mul_le_mul_of_nonneg_right (gain_bound h (exp_pos _) (shift_lt ht))
    (show 0 ≤ (C+2*k c s r)*t^2 by positivity)
  rw [moved_second h (exp_pos _) (shift_lt ht),err]
  linarith only [D_shift h ht,f,g]

theorem near_turning (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hc : 0 ≤ C) (hy : -C*t^2 ≤ Y c s r-y) (he : err c s r C*t ≤ q c s r) :
    q c s r*t ≤ d₂ c s y (r*exp (-t)) := by
  linarith only [shift_second h ht ht' hc hy,mul_le_mul_of_nonneg_right he ht.le]

theorem shifted_deriv (h : Interior c s r) (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (deriv (phase c s x y)) (d₂ c s y (r*exp (-t))) (log r-t) := by
  have e : exp (log r-t) = r*exp (-t) := by rw [sub_eq_add_neg,exp_add,exp_log h.radius]
  have a : Interior c s (exp (log r-t)) := by
    rw [e]
    exact inside h (exp_pos _) (shift_lt ht)
  have d := phase_second a x y
  rwa [e] at d

end AngleTurning