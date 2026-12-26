import UseFiniteGridAudit
import UseColumn

noncomputable section
namespace ConsumerGrid
open ConsumerShift Real

theorem quotient_valid_iff (s h : ℝ) (m : ℕ) :
    (gridMoment s h m = moment s h *
      ((Real.exp (s*h*(m:ℝ))-1)/(Real.exp (s*h)-1))) ↔
      s ≠ 0 ∨ h = 0 ∨ m = 0 := by
  by_cases hs : s = 0
  · subst s
    simp [gridMoment, moment, or_comm]
  by_cases hh : h = 0
  · subst h
    simp [gridMoment, moment]
  have hn : Real.exp (s*h) - 1 ≠ 0 := sub_ne_zero.mpr
    (fun e => mul_ne_zero hs hh (Real.exp_injective (e.trans Real.exp_zero.symm)))
  refine ⟨fun _ => Or.inl hs, fun _ => ?_⟩
  simp only [gridMoment, moment, hs, ↓reduceIte]
  rw [show s * ((m:ℝ) * h) = s*h*(m:ℝ) by ring]
  field_simp

theorem step_pos (s : ℝ) {h : ℝ} (hh : 0 < h) : 0 < moment s h := by
  rcases lt_trichotomy s 0 with hs|hs|hs
  · rw [moment, ite_eq_right hs.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos hs hh))) hs
  · simpa [moment, hs] using hh
  · rw [moment, ite_eq_right hs.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hs hh))) hs

theorem ratio_audit (s : ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    moment s ((m:ℝ)*h) / moment s h =
      ∑ i : Fin m, Real.exp (h*s) ^ (i:ℕ) := by
  change gridMoment s h m / moment s h = _
  rw [gridMoment_geometric, mul_comm, mul_div_cancel_right₀ _ (step_pos s hh).ne']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end ConsumerGrid
#print axioms ConsumerGrid.no_unconditional_geometric_fraction
#print axioms ConsumerGrid.quotient_valid_iff
#print axioms ConsumerGrid.step_pos
#print axioms ConsumerGrid.ratio_audit

