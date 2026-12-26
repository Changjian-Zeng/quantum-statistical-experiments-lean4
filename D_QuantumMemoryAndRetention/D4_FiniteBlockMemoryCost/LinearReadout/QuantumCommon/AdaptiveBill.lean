import QuantumCommon.AdaptivePayment

/-! Summation for a fixed outcome, omitting pairs with a zero spectral weight. -/
namespace QuantumCommon

theorem adaptive_bill {d : ℕ} {a b u : ℝ} (p q : Fin d → ℝ)
    (c : Fin d → Fin d → ℂ) (r A B : Fin d → Fin d → ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hc : (∑ i, ∑ j, Real.sqrt (p i * q j) * ‖c i j‖) ≤ 2 * (d : ℝ) * Real.sqrt (a*b))
    (he : ∀ i j, p i*q j ≠ 0 →
      r i j ≤ 2 * ‖c i j‖ ∧ (a*b = 0 → A i j = 0 ∧ B i j = 0) ∧
      (if u*b < a then u*q j*B i j else p i*A i j) * Real.sqrt (a*b) =
        r i j * Real.sqrt (p i*q j) * min a (u*b)) :
    (∑ i, ∑ j, if p i*q j = 0 then 0 else
      if u*b < a then u*q j*B i j else p i*A i j) ≤ 4 * (d : ℝ) * min a (u*b) := by
  have hm : 0 ≤ min a (u*b) := le_min ha (mul_nonneg hu hb)
  rcases (mul_nonneg ha hb).eq_or_lt with hz | hz
  · refine le_trans ?_ (show 0 ≤ 4 * (d : ℝ) * min a (u*b) from
      mul_nonneg (by positivity) hm)
    refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
    by_cases h : p i*q j = 0
    · simp [h]
    obtain ⟨hA,hB⟩ := (he i j h).2.1 hz.symm
    simp [h, hA, hB]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hz)
  calc
    _ ≤ ∑ i, ∑ j, 2 * (Real.sqrt (p i*q j) * ‖c i j‖) * min a (u*b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : p i*q j = 0
      · rw [ite_eq_left h, zero_mul]
        exact mul_nonneg (by positivity) hm
      rw [ite_eq_right h, (he i j h).2.2]
      refine mul_le_mul_of_nonneg_right ?_ hm
      exact (mul_le_mul_of_nonneg_right (he i j h).1 (Real.sqrt_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)) hm
      exact h.trans_eq (by ring)

end QuantumCommon
