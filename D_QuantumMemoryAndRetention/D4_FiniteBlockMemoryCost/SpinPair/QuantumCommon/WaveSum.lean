import QuantumCommon.Core

/-! A common square-sum bound over a family of weighted correlations. -/
namespace QuantumCommon

theorem band_sum {T J : Type} [Fintype T] [Fintype J]
    (f : T → J → ℝ) (g : J → ℝ) (w : J → T → ℝ)
    {N c : ℝ} {k : ℕ} (hN : 0 < N) (hc : 0 < c)
    (hw : ∀ j t, 0 ≤ w j t) (hf : ∀ t, ∑ j, (f t j)^2 ≤ N)
    (hg : ∑ j, (g j)^2 ≤ N) (hk : ∀ j, (∑ t, w j t) ≤ (k : ℝ))
    (hl : ∀ t, c*N ≤ ∑ j, f t j * g j * Real.sqrt (w j t)) :
    (Fintype.card T : ℝ) * c^2 ≤ (k : ℝ) := by
  have ht (t) : c^2 * N ≤ ∑ j, (g j)^2 * w j t := by
    apply le_of_mul_le_mul_left _ hN
    calc
      _ = (c*N)^2 := by ring
      _ ≤ (∑ j, f t j * g j * Real.sqrt (w j t))^2 :=
        pow_le_pow_left₀ (mul_pos hc hN).le (hl t) _
      _ ≤ (∑ j, (f t j)^2) * ∑ j, (g j * Real.sqrt (w j t))^2 := by
        simp only [mul_assoc]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (f t) (fun j => g j * Real.sqrt (w j t))
      _ ≤ _ := by
        simp only [mul_pow, Real.sq_sqrt (hw _ _)]
        exact mul_le_mul_of_nonneg_right (hf t)
          (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hw j t))
  apply le_of_mul_le_mul_right _ hN
  calc
    _ = ∑ _t : T, c^2 * N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ t, ∑ j, (g j)^2 * w j t := Finset.sum_le_sum fun t _ => ht t
    _ ≤ ∑ j, (g j)^2 * (k : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hk j) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hg (by positivity)

end QuantumCommon
