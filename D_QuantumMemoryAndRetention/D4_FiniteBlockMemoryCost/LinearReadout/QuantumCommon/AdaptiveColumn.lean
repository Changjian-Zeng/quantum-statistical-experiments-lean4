import QuantumCommon.Core

/-! A column estimate from two scalar sum bounds. -/
namespace QuantumCommon

variable {d : ℕ} {x y : Fin d → ℝ} {a b : ℝ}

theorem adaptive_column_le (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sx : ∑ i, x i ≤ 2*a) (sy : ∑ j, y j ≤ 2*b)
    {h : Fin d → Fin d → ℝ} (hh : ∀ i j, h i j ^ 2 ≤ x i * y j) :
    ∑ i, ∑ j, h i j ≤ 2 * (d : ℝ) * Real.sqrt (a*b) := by
  have ht : (∑ i, ∑ j, h i j ^ 2) ≤ 2*a * (2*b) := by
    calc
      _ ≤ ∑ i, ∑ j, x i * y j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh i j
      _ = (∑ i, x i) * ∑ j, y j := by simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := mul_le_mul sx sy (Finset.sum_nonneg fun j _ => hy j) ((Finset.sum_nonneg fun i _ => hx i).trans sx)
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ij : Fin d × Fin d => h ij.1 ij.2) (fun _ => (1 : ℝ))
  simp only [Fintype.sum_prod_type, mul_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul] at hs
  have hsq : (∑ i, ∑ j, h i j) ^ 2 ≤ (2 * (d : ℝ) * Real.sqrt (a*b)) ^ 2 := by
    refine hs.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
    ring
  exact le_of_sq_le_sq hsq (by positivity)

theorem adaptive_column (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sx : ∑ i, x i ≤ 2*a) (sy : ∑ j, y j ≤ 2*b) :
    ∑ i, ∑ j, Real.sqrt (x i * y j) ≤ 2 * (d : ℝ) * Real.sqrt (a*b) := by
  exact adaptive_column_le hx hy ha hb sx sy fun i j =>
    (Real.sq_sqrt (mul_nonneg (hx i) (hy j))).le

end QuantumCommon
