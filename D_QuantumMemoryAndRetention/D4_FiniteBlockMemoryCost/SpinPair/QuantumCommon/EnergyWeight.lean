import QuantumCommon.Core
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Multiplicities, weights and the spectral slope in a two-level system. -/
noncomputable section
namespace QuantumCommon

def spinWeight (p : ℝ) (n b i : ℕ) : ℝ :=
  ((n.choose b : ℝ) - (if b = 0 then 0 else (n.choose (b-1) : ℝ))) *
    (1-p)^(n-b-i) * p^(b+i)

def spinSlope (p : ℝ) : ℝ := Real.log ((1-p)/p)

variable {p E t : ℝ} {n b i : ℕ}

theorem spin_mult_pos (hb : 2*b ≤ n) :
    0 < (n.choose b : ℝ) - (if b = 0 then 0 else (n.choose (b-1) : ℝ)) := by
  cases b with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, sub_pos, Nat.cast_lt]
    have h : n.choose k * (k+1) < n.choose (k+1) * (k+1) := by
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
    exact Nat.lt_of_mul_lt_mul_right h

theorem spin_slope_pos (hp : 0 < p) (hq : p < 1/2) : 0 < spinSlope p :=
  Real.log_pos ((one_lt_div hp).mpr (by linarith))

theorem spin_slope_ratio (hp : 0 < p) (hq : p < 1/2) :
    Real.exp (-spinSlope p) = p/(1-p) := by
  rw [spinSlope, Real.exp_neg, Real.exp_log (div_pos (by linarith) hp), inv_div]

theorem spin_weight_pos (hp : 0 < p) (hq : p < 1/2) (hb : 2*b ≤ n) (_hi : i ≤ n-2*b) :
    0 < spinWeight p n b i :=
  mul_pos (mul_pos (spin_mult_pos hb) (pow_pos (by linarith : 0 < 1-p) _)) (pow_pos hp _)

theorem spin_weight_succ (_hp : 0 < p) (hq : p < 1/2) (hb : 2*b ≤ n) (hi : i < n-2*b) :
    spinWeight p n b (i+1) = spinWeight p n b i * (p/(1-p)) := by
  have hn : n-b-i = n-b-(i+1)+1 := by omega
  have hz : 1-p ≠ 0 := by linarith
  unfold spinWeight
  rw [hn, pow_succ, ← Nat.add_assoc b i, pow_succ p]
  field_simp

theorem spin_weight_exp (hp : 0 < p) (hq : p < 1/2) (hb : 2*b ≤ n) (hi : i ≤ n-2*b) :
    spinWeight p n b i = spinWeight p n b 0 * Real.exp (-spinSlope p * (i : ℝ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [spin_weight_succ hp hq hb hi, ih (by omega), Nat.cast_succ, mul_add, mul_one,
      Real.exp_add, spin_slope_ratio hp hq, mul_assoc]

theorem spin_weight_scale (hp : 0 < p) (hq : p < 1/2) (hb : 2*b ≤ n) (hi : i ≤ n-2*b)
    (h : E + spinSlope p * (i : ℝ) ≤ t) :
    1 ≤ Real.exp (t-E) / spinWeight p n b 0 * spinWeight p n b i := by
  have hw := spin_weight_pos hp hq hb (Nat.zero_le _)
  rw [spin_weight_exp hp hq hb hi, ← mul_assoc, div_mul_cancel₀ _ hw.ne',
    ← Real.exp_add, Real.one_le_exp_iff]
  linarith

end QuantumCommon
