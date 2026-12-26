import QuantumCommon.BlockRate

/-! The scalar threshold for two simultaneous power inequalities.
A target with erasure probability one gives no restriction. -/
noncomputable section
namespace QuantumCommon
open Real
variable {x y p q : ℝ}

/-- Used only for `min p q < 1`. If both targets are trivial there
is no finite maximal rate, and the free case is treated separately. -/
def crossSlope (x y p q : ℝ) : ℝ :=
  if p = 1 then log y / log q
  else if q = 1 then log x / log p
  else min (log x / log p) (log y / log q)

theorem edge_power_linear (hx : 0 < x) (hp : 0 < p) (hp' : p < 1) (n m : ℕ) :
    x^n ≤ p^m ↔ (m:ℝ) ≤ (log x / log p)*n := by
  rw [← Real.log_le_log_iff (pow_pos hx n) (pow_pos hp m), Real.log_pow,
    Real.log_pow, div_mul_eq_mul_div, le_div_iff_of_neg (Real.log_neg hp hp'),
    mul_comm (log x)]

theorem edge_joint_linear (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1) (h : min p q < 1) (n m : ℕ) :
    (x^n ≤ p^m ∧ y^n ≤ q^m) ↔ (m:ℝ) ≤ crossSlope x y p q * n := by
  unfold crossSlope
  rcases hp.2.eq_or_lt with ep | ep
  · have hq' : q < 1 := (min_lt_iff.mp h).resolve_left ep.not_lt
    rw [ite_eq_left ep, ep, one_pow, and_iff_right (pow_le_one₀ hx.1.le hx.2)]
    exact edge_power_linear hy.1 hq.1 hq' n m
  rw [ite_eq_right ep.ne, edge_power_linear hx.1 hp.1 ep]
  rcases hq.2.eq_or_lt with eq | eq
  · rw [ite_eq_left eq, eq, one_pow, and_iff_left (pow_le_one₀ hy.1.le hy.2)]
  rw [ite_eq_right eq.ne, edge_power_linear hy.1 hq.1 eq,
    min_mul_of_nonneg _ _ (Nat.cast_nonneg n), le_min_iff]

theorem crossSlope_nonneg (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1)
    (hp : p ∈ Set.Ioc (0:ℝ) 1) (hq : q ∈ Set.Ioc (0:ℝ) 1) (h : min p q < 1) :
    0 ≤ crossSlope x y p q := by
  have e := (edge_joint_linear hx hy hp hq h 1 0).mp
    ⟨by simpa using hx.2, by simpa using hy.2⟩
  simpa using e

end QuantumCommon
