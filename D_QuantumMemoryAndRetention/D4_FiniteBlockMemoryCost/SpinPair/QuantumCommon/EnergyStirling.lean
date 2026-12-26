import QuantumCommon.EnergyWeight
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! An exact factorization of the binomial probability at its mean. -/
namespace QuantumCommon
open Real Stirling

private theorem spin_factorial {k : ℕ} (hk : 0 < k) :
    stirlingSeq k * √(2*k : ℝ) = (k.factorial : ℝ) / ((k : ℝ) / exp 1)^k := by
  rw [stirlingSeq, div_mul_eq_mul_div]
  field_simp

private theorem spin_binomial_identity {n b : ℕ} (hb : 0 < b) (hn : b < n) :
    (n.choose b : ℝ) * (1-(b : ℝ)/n)^(n-b) * ((b : ℝ)/n)^b *
      (stirlingSeq b * √(2*b : ℝ)) * (stirlingSeq (n-b) * √(2*(n-b : ℕ) : ℝ)) =
      stirlingSeq n * √(2*n : ℝ) := by
  have hd := Nat.sub_pos_of_lt hn
  have hn' := hb.trans hn
  have hs : 1-(b : ℝ)/n = ((n-b : ℕ) : ℝ)/n := by
    rw [Nat.cast_sub hn.le, sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]
  have hf := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_mul_factorial_mul_factorial hn.le)
  simp only [Nat.cast_mul] at hf
  rw [spin_factorial hb, spin_factorial hd, spin_factorial hn', hs, ← hf]
  rw [div_pow, div_pow, div_pow, div_pow, div_pow,
    show (n : ℝ)^n = (n : ℝ)^b * (n : ℝ)^(n-b) by rw [← pow_add, Nat.add_sub_of_le hn.le],
    show exp 1 ^ n = exp 1 ^ b * exp 1 ^ (n-b) by rw [← pow_add, Nat.add_sub_of_le hn.le]]
  field_simp

private theorem spin_root_identity {n b : ℕ} (hb : 0 < b) (hn : b < n) :
    √(2*n : ℝ) * √(n : ℝ) * √(2*((b : ℝ)/n)*(1-(b : ℝ)/n)) =
      √(2*b : ℝ) * √(2*(n-b : ℕ) : ℝ) := by
  have hn' := hb.trans hn
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity), Nat.cast_sub hn.le]
  congr 1
  field_simp

theorem spin_stirling {n b : ℕ} (hb : 0 < b) (hn : b < n) :
    √(n : ℝ) * ((n.choose b : ℝ) * (1-(b : ℝ)/n)^(n-b) * ((b : ℝ)/n)^b) *
      (stirlingSeq b * stirlingSeq (n-b) * √(2*((b : ℝ)/n)*(1-(b : ℝ)/n))) =
      stirlingSeq n := by
  have hn' := hb.trans hn
  apply mul_right_cancel₀ (by positivity : √(2*n : ℝ) ≠ 0)
  rw [← spin_binomial_identity hb hn]
  linear_combination
    ((n.choose b : ℝ) * (1-(b : ℝ)/n)^(n-b) * ((b : ℝ)/n)^b *
      stirlingSeq b * stirlingSeq (n-b)) * spin_root_identity hb hn

end QuantumCommon
