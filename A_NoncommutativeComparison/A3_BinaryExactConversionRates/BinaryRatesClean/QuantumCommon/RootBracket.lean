import QuantumCommon.RootFactor

/-! Fixed exponential comparisons bound a limiting root from both sides. -/
namespace QuantumCommon
open Filter

private theorem geometric_roots {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (p^n) ^ (1/(n:ℝ))) atTop (nhds p) := by
  apply (tendsto_const_nhds (x := p)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_natCast_mul hp.le, mul_one_div, div_self hn'.ne', Real.rpow_one]

theorem root_bracket {a : ℕ → ℝ} {r p q b : ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun n : ℕ => (a n) ^ (1/(n:ℝ))) atTop (nhds r))
    (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) :
    ((∀ n : ℕ, p^n / b ≤ a n) → p ≤ r) ∧ ((∀ n : ℕ, a n ≤ q^n) → r ≤ q) := by
  constructor
  · intro hlow
    have hl := root_order_factor (a := fun n => p^n) (fun n => (pow_pos hp n).le) ha
      (geometric_roots hp) h (n := 1) (m := 1) zero_lt_one zero_lt_one (inv_pos.mpr hb)
      (fun k => by simpa only [div_eq_mul_inv, one_mul] using hlow k)
    simpa only [pow_one] using hl
  · intro hupp
    have hu := root_order (b := fun n => q^n) ha (fun n => (pow_pos hq n).le)
      h (geometric_roots hq) (n := 1) (m := 1) zero_lt_one zero_lt_one
      (fun k => hupp (1*k))
    simpa only [pow_one] using hu

end QuantumCommon

