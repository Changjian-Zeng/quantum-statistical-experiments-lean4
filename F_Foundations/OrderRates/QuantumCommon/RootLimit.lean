import QuantumCommon.WordMoment
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A sublinear logarithmic loss does not affect the exponential rate. -/
namespace QuantumCommon
open Filter Real
open scoped Topology

theorem exponent_of_sandwich {a : ℕ → ℝ} {P : ℝ} (hp : 0 < P)
    (hu : ∀ n : ℕ, a n ≤ 2*P^n)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, P^n * exp (-(ε*n)) ≤ a n) :
    Tendsto (fun n : ℕ => log (a n) / n) atTop (nhds (log P)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c,hbc,hc⟩ := exists_between hb
    filter_upwards [hl (log P - c) (sub_pos.mpr hc), eventually_gt_atTop 0] with n h hn
    have h₀ : (0:ℝ) < n := by exact_mod_cast hn
    have hlog := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hlog
    exact hbc.trans_le ((le_div_iff₀ h₀).mpr (by linarith))
  · intro b hb
    obtain ⟨N,hN⟩ := exists_nat_gt (log 2 / (b-log P))
    filter_upwards [hl 1 zero_lt_one, eventually_gt_atTop N] with n h hn
    have h₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog := Real.log_le_log (lt_of_lt_of_le (by positivity) h) (hu n)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    have hfar := (div_lt_iff₀ (sub_pos.mpr hb)).mp (hN.trans (Nat.cast_lt.mpr hn))
    exact (div_lt_iff₀ h₀).mpr (by linarith)

theorem root_of_log_limit {a : ℕ → ℝ} {P : ℝ} (hp : 0 < P)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : Tendsto (fun n : ℕ => log (a n) / n) atTop (nhds (log P))) :
    Tendsto (fun n : ℕ => (a n) ^ (1 / (n:ℝ))) atTop (nhds P) := by
  have ht := h.rexp
  rw [Real.exp_log hp] at ht
  apply ht.congr'
  filter_upwards [ha] with n hn
  rw [Real.rpow_def_of_pos hn, mul_one_div]

end QuantumCommon
