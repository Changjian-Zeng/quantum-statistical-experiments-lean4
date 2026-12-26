import QuantumCommon.PhaseSlopes

noncomputable section
namespace QuantumCommon
open Real

def phaseRadial (c s x y t : ℝ) : ℝ :=
  x * log t - (1-y)*log (c+s*t) - y*log (s-c*t) -
    (phaseEntropy y - phaseEntropy x)/2

def phaseTrial (a x : ℝ) : ℝ := exp (-a) * √(x/(1-x))

private theorem log_component {u p w : ℝ} (hu : 0 < u) (hp : 0 < p) (hw : 0 < w) :
    u*(log p-log u-log w) ≤ p/w-u := by
  have hl := log_le_sub_one_of_pos (div_pos (div_pos hp hu) hw)
  rw [log_div (by positivity) hw.ne', log_div hp.ne' hu.ne'] at hl
  refine (mul_le_mul_of_nonneg_left hl hu.le).trans_eq ?_
  field_simp

theorem phase_support_entropy {p q w y : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hy : 0 < y) (hy' : 0 < 1-y) (hs : p+q ≤ w) :
    (1-y)*log p + y*log q + phaseEntropy y ≤ log w := by
  have hw := (add_pos hp hq).trans_le hs
  have hl := log_component hy' hp hw
  have hr := log_component hy hq hw
  have hm : p/w + q/w ≤ 1 := by rw [← add_div,div_le_one hw]; exact hs
  unfold phaseEntropy
  linarith only [hl,hr,hm]

theorem phase_trial_radial {c s a b e x y : ℝ}
    (hx : 0 < x) (hx' : 0 < 1-x) (hy : 0 < y) (hy' : 0 < 1-y)
    (h₁ : 0 < c+s*phaseTrial a x) (h₂ : 0 < s-c*phaseTrial a x)
    (h : (c+s*phaseTrial a x)^2 + exp (-2*b)*(s-c*phaseTrial a x)^2 ≤
      exp (-2*e)*(1+exp (2*a)*(phaseTrial a x)^2)) :
    e-a*x-b*y ≤ phaseRadial c s x y (phaseTrial a x) := by
  have he : 1 + exp (2*a)*(phaseTrial a x)^2 = 1/(1-x) := by
    rw [phaseTrial, mul_pow,Real.sq_sqrt (div_pos hx hx').le,← mul_assoc,
      ← exp_nat_mul,← exp_add,show 2*a + (↑(2:ℕ):ℝ) * -a = 0 by norm_num,
      exp_zero,one_mul]
    field_simp
    ring
  rw [he] at h
  have hm := phase_support_entropy (by positivity) (by positivity) hy hy' h
  rw [log_pow, log_mul (exp_pos _).ne' (by positivity),log_pow,log_exp,
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_div one_ne_zero hx'.ne', log_one] at hm
  have ht : log (phaseTrial a x) = -a + (log x - log (1-x))/2 := by
    rw [phaseTrial,log_mul (by positivity) (by positivity),log_exp,log_sqrt (by positivity),
      log_div hx.ne' hx'.ne']
  rw [phaseRadial,ht]
  unfold phaseEntropy at hm ⊢
  push_cast at hm
  linarith only [hm]

end QuantumCommon
