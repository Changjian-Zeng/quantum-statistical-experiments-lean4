import RayBase

noncomputable section
namespace RayForms
open Real

set_option maxHeartbeats 500000

structure PeakAt (ψ : ℝ → ℝ) (N b D s : ℝ) : Prop where
  lo : 0 ≤ s
  hi : s ≤ b / 2
  maximal : ∀ z : ℝ, 0 ≤ z → z ≤ b / 2 →
    log (ψ (exp (N * (z - b)))) - D * N * z ^ 2 ≤
      log (ψ (exp (N * (s - b)))) - D * N * s ^ 2

variable {ψ : ℝ → ℝ} {N b D s a η C : ℝ}

theorem peak_shift (hn : 0 < N) (p : PeakAt ψ N b D s) (ha : 0 < a)
    (hx : 0 < ψ (exp (N * (s - b)))) (hay : 0 < ψ (a * exp (N * (s - b))))
    (lo : 0 ≤ s + log a / N) (hi : s + log a / N ≤ b / 2) :
    ψ (a * exp (N * (s - b))) / ψ (exp (N * (s - b))) ≤
      a ^ (2 * D * s) * exp (D * (log a) ^ 2 / N) := by
  have e : N * ((s + log a / N) - b) = log a + N * (s - b) := by
    field_simp
    ring
  have diff : D * N * (s + log a / N) ^ 2 - D * N * s ^ 2 =
      log a * (2 * D * s) + D * (log a) ^ 2 / N := by
    field_simp
    ring
  have h := p.maximal _ lo hi
  rw [e, exp_add, exp_log ha] at h
  rw [rpow_def_of_pos ha, ← exp_add, ← Real.log_le_iff_le_exp (div_pos hay hx),
    log_div hay.ne' hx.ne']
  linarith only [diff, h]

theorem peak_location (hn : 0 < N) (hd : 0 < D) (p : PeakAt ψ N b D s)
    (hx : 0 < ψ (exp (N * (s - b)))) (base : exp (η * N) ≤ ψ (exp (-N * b)))
    (top : ψ (exp (N * (s - b))) ≤ exp (C * N)) (gap : 1 + C < D * (b / 4) ^ 2)
    (heta : 0 < η) :
    s < b / 4 ∧ exp (η * N) ≤ ψ (exp (N * (s - b))) := by
  have h := p.maximal 0 le_rfl (p.lo.trans p.hi)
  rw [show N * (0 - b) = -N * b by ring, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero] at h
  have l := log_le_log (exp_pos _) base
  have u := log_le_log hx top
  rw [log_exp] at l u
  constructor
  · by_contra! ge
    have bp : 0 ≤ b / 4 := by linarith [p.lo, p.hi]
    have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp ge 2) hd.le
    have d := mul_lt_mul_of_pos_right (gap.trans_le k) hn
    linarith only [d, l, h, u, mul_pos heta hn, hn]
  · apply (log_le_log_iff (exp_pos _) hx).mp
    rw [log_exp]
    linarith only [l, h, show 0 ≤ D * N * s ^ 2 by positivity]

end RayForms

#print axioms RayForms.PeakAt
#print axioms RayForms.peak_shift
#print axioms RayForms.peak_location
