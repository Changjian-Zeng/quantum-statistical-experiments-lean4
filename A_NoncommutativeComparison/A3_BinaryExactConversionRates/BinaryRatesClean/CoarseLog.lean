import DimensionBound

noncomputable section
namespace ExteriorPowers
open Real

theorem coarse_log {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (h : |log a - log x| < log 2 / 2) (k : |log b - log y| < log 2 / 2) :
    a * y ≤ 2 * (b * x) := by
  apply (log_le_log_iff (mul_pos ha hy) (mul_pos two_pos (mul_pos hb hx))).mp
  rw [log_mul ha.ne' hy.ne', log_mul two_pos.ne' (mul_pos hb hx).ne', log_mul hb.ne' hx.ne']
  linarith only [(abs_lt.mp h).2, (abs_lt.mp k).1]

theorem strict_log {a b x y : ℝ} (_ha : 0 < a) (_hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    {δ : ℝ} (h : |log a - log x| < δ) (k : |log b - log y| < δ)
    (e : 2 * δ ≤ log a - log b) : y < x := by
  apply (log_lt_log_iff hy hx).mp
  linarith only [(abs_lt.mp h).2, (abs_lt.mp k).1, e]

end ExteriorPowers
#print axioms ExteriorPowers.coarse_log
#print axioms ExteriorPowers.strict_log
