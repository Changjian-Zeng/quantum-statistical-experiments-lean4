import Check14Clean
noncomputable section
namespace ConsumerGrid
open ConsumerShift Real

theorem step_ne_iff (s h : ℝ) : moment s h ≠ 0 ↔ h ≠ 0 := by
  by_cases hs : s = 0
  · simp [moment, hs]
  rw [moment, ite_eq_right hs]
  refine ⟨fun e hh => e (by simp [hh]), fun hh => div_ne_zero ?_ hs⟩
  exact sub_ne_zero.mpr fun e => mul_ne_zero hs hh
    (Real.exp_injective (e.trans Real.exp_zero.symm))

theorem ratio_exact_iff (s h : ℝ) (m : ℕ) :
    (moment s ((m:ℝ)*h) / moment s h =
      ∑ i : Fin m, Real.exp (h*s) ^ (i:ℕ)) ↔ h ≠ 0 ∨ m = 0 := by
  by_cases hh : h = 0
  · subst h
    simp [moment, eq_comm]
  refine iff_of_true ?_ (Or.inl hh)
  change gridMoment s h m / moment s h = _
  rw [gridMoment_geometric, mul_comm, mul_div_cancel_right₀ _ ((step_ne_iff s h).mpr hh)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem moment_strictMono (s : ℝ) : StrictMono (moment s) := by
  intro x y h
  have hstep := step_pos s (sub_pos.mpr h)
  have e := moment_add s x (y-x)
  rw [show x+(y-x)=y by ring] at e
  rw [e]
  exact lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) hstep)

end ConsumerGrid
#print axioms ConsumerGrid.step_ne_iff
#print axioms ConsumerGrid.ratio_exact_iff
#print axioms ConsumerGrid.moment_strictMono
