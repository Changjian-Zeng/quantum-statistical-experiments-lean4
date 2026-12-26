import PeakConclusion

noncomputable section
namespace ExteriorPowers
open CongruentForms

theorem dimension_loss {d : ℕ} {u : ℝ} (hu : 1 < u) :
    ∃ n : ℕ, 0 < n ∧ 2 * ((n : ℝ) + 1) ^ d < u ^ n := by
  by_contra! h
  apply hu.not_ge
  apply growth_limit (D := 1) (k := d + 1) (zero_le_one.trans hu.le) zero_le_one one_pos
  intro n hn
  rw [Real.rpow_one, Real.rpow_one, one_pow, mul_one, pow_succ, mul_comm]
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (h n hn).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem real_absorb {a b u : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u)
    (hn : 0 < n) (h : a ^ n ≤ u ^ n * b ^ n) : a ≤ u * b := by
  apply (pow_le_pow_iff_left₀ ha (mul_nonneg hu.le hb) hn.ne').mp
  rwa [mul_pow]

end ExteriorPowers
#print axioms ExteriorPowers.dimension_loss
#print axioms ExteriorPowers.real_absorb
