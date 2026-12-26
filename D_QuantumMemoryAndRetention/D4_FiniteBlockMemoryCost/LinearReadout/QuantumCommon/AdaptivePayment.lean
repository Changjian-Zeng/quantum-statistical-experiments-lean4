import QuantumCommon.Core

/-! A threshold-independent pair of nonnegative factors. -/
namespace QuantumCommon

theorem adaptive_payment {a b p q r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) (hz : a*b = 0 → r = 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A * B = r^2 ∧ (a*b = 0 → A = 0 ∧ B = 0) ∧
      ∀ u : ℝ, 0 ≤ u → (if u*b < a then u*q*B else p*A) * Real.sqrt (a*b) =
        r * Real.sqrt (p*q) * min a (u*b) := by
  rcases (mul_nonneg ha hb).eq_or_lt with h | h
  · refine ⟨0, 0, le_rfl, le_rfl, by simp [hz h.symm], fun _ => ⟨rfl,rfl⟩, ?_⟩
    intro u _
    simp [hz h.symm]
  let w := Real.sqrt (a*b)
  let v := Real.sqrt (p*q)
  have hw : 0 < w := Real.sqrt_pos.mpr h
  have hv : 0 < v := Real.sqrt_pos.mpr (mul_pos hp hq)
  let A := r * v * a / (p*w)
  let B := r * v * b / (q*w)
  have hA : A * (p*w) = r * v * a := div_mul_cancel₀ _ (mul_pos hp hw).ne'
  have hB : B * (q*w) = r * v * b := div_mul_cancel₀ _ (mul_pos hq hw).ne'
  refine ⟨A, B, by unfold A; positivity, by unfold B; positivity, ?_,
    fun e => (h.ne' e).elim, ?_⟩
  · apply mul_right_cancel₀ (mul_pos (mul_pos hp hw) (mul_pos hq hw)).ne'
    calc
      _ = A * (p*w) * (B * (q*w)) := by ring
      _ = r^2 * (v^2 * (a*b)) := by rw [hA, hB]; ring
      _ = _ := by
        rw [show v^2 = p*q from Real.sq_sqrt (mul_pos hp hq).le,
          show a*b = w^2 from (Real.sq_sqrt h.le).symm]
        ring
  · intro u _
    by_cases hu : u*b < a
    · rw [ite_eq_left hu, min_eq_right hu.le]
      change u*q*B*w = r*v*(u*b)
      linear_combination u * hB
    rw [ite_eq_right hu, min_eq_left (le_of_not_gt hu)]
    change p*A*w = r*v*a
    linear_combination hA

end QuantumCommon
