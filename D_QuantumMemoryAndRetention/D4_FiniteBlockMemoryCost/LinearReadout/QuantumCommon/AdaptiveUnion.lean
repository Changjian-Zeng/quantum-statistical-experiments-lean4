import QuantumCommon.AdaptiveMass

/-! The union of row and column witnesses has bounded total weight. -/
namespace QuantumCommon

theorem adaptive_union {d : ℕ} (m : Fin d → Fin d → ℝ) (C : ℝ)
    [DecidableRel (crossSparse m C)] (hm : ∀ i j, 0 ≤ m i j) (hc : 0 < C) :
    C * (∑ i, ∑ j, if crossSparse m C i j then m i j else 0) ≤ 2 * (d:ℝ) := by
  classical
  have hr := adaptive_mass m C hm hc
  have hl := adaptive_mass (Function.swap m) C (fun i j => hm j i) hc
  rw [Finset.sum_comm] at hl
  rw [two_mul]
  refine le_trans ?_ (add_le_add hr hl)
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show Function.swap m j i = m i j from rfl]
  by_cases h : rowSparse m C i j <;>
    by_cases h' : rowSparse (Function.swap m) C j i <;>
    simp [crossSparse, h, h', hm i j]

end QuantumCommon
