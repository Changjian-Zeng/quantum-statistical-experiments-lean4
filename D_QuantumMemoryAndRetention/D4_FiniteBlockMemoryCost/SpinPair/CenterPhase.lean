import CenterDrop

noncomputable section
namespace AngleCenter
open Real Set AngleContact AngleSaddle AngleScale AngleTurning

def residual (c s r y t : ℝ) :=
  phase c s (X r) y (log r-t) - phase c s (X r) y (log r) +
    B c s r*(Y c s r-y)*t - q c s r*t^3/3

def slope (c s r y t : ℝ) :=
  -d₁ c s (X r) y (r*exp (-t)) + B c s r*(Y c s r-y) - q c s r*t^2

variable {c s r t y : ℝ}

theorem residual_deriv (h : Interior c s r) (ht : 0 ≤ t) (y : ℝ) :
    HasDerivAt (residual c s r y) (slope c s r y t) t := by
  have e : exp (log r-t) = r*exp (-t) := by rw [sub_eq_add_neg,exp_add,exp_log h.radius]
  have i : Interior c s (exp (log r-t)) := by
    rw [e]
    rcases ht.eq_or_lt with a|a
    · rw [← a,neg_zero,exp_zero,mul_one]
      exact h
    exact inside h (exp_pos _) (shift_lt a)
  have a := (phase_first i (X r) y).comp t ((hasDerivAt_id' t).const_sub (log r))
  have b := (hasDerivAt_id' t).const_mul (B c s r*(Y c s r-y))
  have d := (((hasDerivAt_id' t).pow 3).const_mul (q c s r)).div_const 3
  convert! (((a.sub_const (phase c s (X r) y (log r))).add b).sub d) using 1
  rw [slope,e]
  norm_num
  ring

theorem slope_bound (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2) (y : ℝ) :
    |slope c s r y t| ≤
      (1+beta c s r)*B c s r*|Y c s r-y| * t + (2+beta c s r)*q c s r*t^3 := by
  have a := beta_pos h
  have b := B_pos h
  have x := exp_pos (-t)
  have z := shift_lt ht
  have d := (B_defect h x z).trans (mul_le_mul_of_nonneg_left (shift_le t) (by positivity))
  have e : slope c s r y t =
      (B c s r-B c s (r*exp (-t)))*(Y c s r-y) +
      (B c s (r*exp (-t))*drop (k c s r) (exp (-t))-q c s r*t^2) := by
    rw [slope,moved_first h x z]; ring
  rw [e]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (cubic_error h ht ht')
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (B_decrease h x z)),mul_right_comm _ |Y c s r-y| t]
  exact mul_le_mul_of_nonneg_right d (abs_nonneg _)

theorem expansion (h : Interior c s r) (ht : 0 < t) (ht' : t ≤ 1/2) (y : ℝ) :
    |phase c s (X r) y (log r-t) - phase c s (X r) y (log r) +
      B c s r*(Y c s r-y)*t - q c s r*t^3/3| ≤
      (1+beta c s r)*B c s r*|Y c s r-y| * t^2 + (2+beta c s r)*q c s r*t^4 := by
  obtain ⟨u,hu,p⟩ := exists_hasDerivAt_eq_slope (residual c s r y) (slope c s r y) ht
    (fun _ h' => (residual_deriv h h'.1 y).continuousAt.continuousWithinAt)
    (fun _ h' => residual_deriv h h'.1.le y)
  have e : residual c s r y 0 = 0 := by simp [residual]
  rw [e,sub_zero,sub_zero] at p
  have g := slope_bound h hu.1 (hu.2.le.trans ht') y
  have a := beta_pos h
  have b := B_pos h
  have z := q_pos h
  change |residual c s r y t| ≤ _
  rw [← (eq_div_iff ht.ne').mp p,abs_mul,abs_of_pos ht]
  have j := mul_le_mul_of_nonneg_left hu.2.le
    (show 0 ≤ (1+beta c s r)*B c s r*|Y c s r-y| by positivity)
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le hu.2.le 3)
    (show 0 ≤ (2+beta c s r)*q c s r by positivity)
  apply (mul_le_mul_of_nonneg_right (g.trans (add_le_add j l)) ht.le).trans_eq
  ring

end AngleCenter