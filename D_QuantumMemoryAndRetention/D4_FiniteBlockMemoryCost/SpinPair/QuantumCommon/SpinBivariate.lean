import QuantumCommon.SpinNormal

namespace QuantumCommon

open Polynomial

private theorem spin_linear_pair {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) :
    (C (C s) - C (C c) * X) * C (C s - C c * X) +
    (C (C c) + C (C s) * X) * C (C c + C s * X) = C X * X + (1 : ℝ[X][X]) := by
  have hq : (C (C c)) ^ 2 + (C (C s)) ^ 2 = (1 : ℝ[X][X]) := by
    simpa only [_root_.map_add, _root_.map_pow, map_one] using
      congrArg (fun x : ℝ => (C (C x) : ℝ[X][X])) hu
  simp only [_root_.map_add, _root_.map_sub, _root_.map_mul]
  linear_combination (C X * X + 1) * hq

theorem spin_bivariate {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (h : ℕ) :
    ∑ j ∈ Finset.range (h + 1), ((h.choose j : ℕ) : ℝ[X][X]) *
      ((spinPoly c s h j).map C * C (spinPoly c s h j)) = (C X * X + 1) ^ h := by
  rw [← spin_linear_pair hu, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  simp only [spinPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_sub, map_C, map_X, _root_.map_mul, _root_.map_pow, mul_pow]
  ring

private theorem spin_diagonal (h i : ℕ) (hi : i ≤ h) :
    ((C X * X + 1 : ℝ[X][X]) ^ h).coeff i = (h.choose i : ℝ[X]) * X ^ i := by
  rw [add_pow, finsetSum_coeff, Finset.sum_eq_single_of_mem i
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [one_pow, mul_one, mul_pow, ← _root_.map_pow, coeff_mul_natCast,
      coeff_C_mul_X_pow, ite_eq_left rfl, mul_comm]
  · intro j _ hji
    rw [one_pow, mul_one, mul_pow, ← _root_.map_pow, coeff_mul_natCast,
      coeff_C_mul_X_pow, ite_eq_right (Ne.symm hji), zero_mul]

theorem spin_gram {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) {h i : ℕ} (hi : i ≤ h) (k : ℕ) :
    ∑ j ∈ Finset.range (h + 1), (h.choose j : ℝ) *
        (spinCoeff c s h j i * spinCoeff c s h j k) =
      if k = i then (h.choose i : ℝ) else 0 := by
  have he := congrArg (fun p : ℝ[X][X] => p.coeff i) (spin_bivariate hu h)
  change _ = ((C X * X + 1 : ℝ[X][X]) ^ h).coeff i at he
  rw [spin_diagonal _ _ hi] at he
  have hf := congrArg (fun p : ℝ[X] => p.coeff k) he
  simpa only [finsetSum_coeff, coeff_natCast_mul, coeff_mul_C, coeff_map, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_zero, mul_one, spinCoeff] using hf

end QuantumCommon
