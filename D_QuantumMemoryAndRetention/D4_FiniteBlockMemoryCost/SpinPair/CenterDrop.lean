import AngleTurning

noncomputable section
namespace AngleCenter
open Real AngleContact AngleSaddle AngleScale AngleTurning

variable {c s r t : ℝ}

theorem one_lower (t : ℝ) : t * exp (-t) ≤ 1-exp (-t) := by
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (exp_pos (-t)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at a
  linarith only [a]

theorem drop_upper (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2) :
    drop (k c s r) (exp (-t)) ≤ k c s r*t^2 + 2*k c s r*t^3 := by
  have p := k_pos h
  have a := pow_le_pow_left₀ (sub_pos.mpr (shift_lt ht)).le (shift_le t) 2
  have b := shift_half ht'
  have u : 1 ≤ (1+2*t)*exp (-t) := by
    linarith only [shift_le t,mul_le_mul_of_nonneg_left b ht.le]
  rw [drop,div_le_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left a p.le,
    mul_le_mul_of_nonneg_left u (show 0 ≤ k c s r*t^2 by positivity)]

theorem drop_lower (h : Interior c s r) (ht : 0 < t) :
    k c s r*t^2 - k c s r*t^3 ≤ drop (k c s r) (exp (-t)) := by
  have p := k_pos h
  have a := pow_le_pow_left₀ (mul_pos ht (exp_pos _)).le (one_lower t) 2
  rw [drop,le_div_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left a p.le,
    mul_le_mul_of_nonneg_left (shift_le t)
      (show 0 ≤ k c s r*t^2*exp (-t) by positivity)]

theorem cubic_error (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2) :
    |B c s (r*exp (-t))*drop (k c s r) (exp (-t))-q c s r*t^2| ≤
      (2+beta c s r)*q c s r*t^3 := by
  have p := k_pos h
  have b := B_pos h
  have g := beta_pos h
  have a := B_pos (inside h (exp_pos _) (shift_lt ht))
  have u := B_decrease h (exp_pos _) (shift_lt ht)
  have e := (B_defect h (exp_pos _) (shift_lt ht)).trans
    (mul_le_mul_of_nonneg_left (shift_le t) (by positivity))
  have i := mul_le_mul_of_nonneg_left (drop_lower h ht) a.le
  have j := mul_le_mul u (drop_upper h ht ht')
    (drop_pos p (exp_pos _) (shift_lt ht)).le b.le
  rw [abs_le,show q c s r = k c s r*B c s r from rfl]
  constructor
  · linarith only [i,mul_le_mul_of_nonneg_right e (show 0 ≤ k c s r*t^2 by positivity),
      mul_le_mul_of_nonneg_right u (show 0 ≤ k c s r*t^3 by positivity)]
  linarith only [j,show 0 ≤ beta c s r*k c s r*B c s r*t^3 by positivity]

end AngleCenter