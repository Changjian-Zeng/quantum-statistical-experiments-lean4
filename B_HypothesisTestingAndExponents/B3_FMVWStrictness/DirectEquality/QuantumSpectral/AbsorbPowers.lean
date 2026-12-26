import QuantumSpectral.Window
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Polynomial factors can be absorbed by any strict enlargement of a positive base. -/
namespace QuantumSpectral
open Filter
open scoped Topology

theorem eventual_power_le {q u : ℝ} (h0 : 0 < q) (hu : q < u) (D : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*((n:ℝ)+1)^D*q^n ≤ u^n := by
  have up := h0.trans hu
  let r := q/u
  have rp : 0 < r := div_pos h0 up
  have ru : r < 1 := (div_lt_one up).mpr hu
  have lim : Tendsto (fun n : ℕ => C*((n:ℝ)+1)^D*r^n) atTop (𝓝 0) := by
    have z := ((tendsto_pow_const_mul_const_pow_of_lt_one D rp.le ru).comp
      (tendsto_add_atTop_nat 1)).const_mul (C/r)
    rw [mul_zero] at z
    refine z.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [← mul_assoc _ (r^n), ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ rp.ne', mul_assoc]
  filter_upwards [lim.eventually_le_const zero_lt_one] with n hn
  apply (div_le_one (pow_pos up n)).mp
  rw [mul_div_assoc, ← div_pow]
  exact hn

theorem absorb_powers {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (D : ℕ) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, scale ε n * (C*((n:ℝ)+1)^D*q^n) ≤ 1 := by
  obtain ⟨u, hu, hu'⟩ := exists_between h1
  have up := h0.trans hu
  refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg up hu'), ?_⟩
  filter_upwards [eventual_power_le h0 hu D C] with n hn
  refine (mul_le_mul_of_nonneg_left hn (scale_pos _ n).le).trans_eq ?_
  rw [scale, Real.exp_nat_mul, Real.exp_neg, Real.exp_log up, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero n up.ne')]

theorem root_limit (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ n, 0 ≤ f n)
    (lower : ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ n : ℕ, 0 < n → c^n ≤ C*((n:ℝ)+1)^D*f n)
    (upper : ∀ q : ℝ, c < q → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ,
      ∀ n : ℕ, 0 < n → f n ≤ C*((n:ℝ)+1)^D*q^n) :
    Tendsto (fun n : ℕ => (f n)^(1/(n:ℝ))) atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    rcases lt_or_ge l 0 with neg | lp
    · exact Eventually.of_forall fun n => neg.trans_le (Real.rpow_nonneg (hf n) _)
    obtain ⟨u, hu, hu'⟩ := exists_between hl
    have up := lp.trans_lt hu
    obtain ⟨C, cp, D, bound⟩ := lower
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventual_power_le up hu' D C] with n hn he
    have e : u^n ≤ f n := (mul_le_mul_iff_right₀
      (by positivity : 0 < C*((n:ℝ)+1)^D)).mp (he.trans (bound n hn))
    have k := Real.rpow_le_rpow (pow_nonneg up.le n) e (by positivity : 0 ≤ 1/(n:ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast up.le hn.ne'] at k
    rw [one_div]
    exact hu.trans_le k
  · intro v hv
    obtain ⟨u, hu, hu'⟩ := exists_between hv
    obtain ⟨q, hq, hq'⟩ := exists_between hu
    obtain ⟨C, _, D, bound⟩ := upper q hq
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventual_power_le (hc.trans_lt hq) hq' D C]
      with n hn he
    have k := Real.rpow_le_rpow (hf n) ((bound n hn).trans he) (by positivity : 0 ≤ 1/(n:ℝ))
    rw [one_div, Real.pow_rpow_inv_natCast (hc.trans hu.le) hn.ne'] at k
    rw [one_div]
    exact k.trans_lt hu'

end QuantumSpectral
