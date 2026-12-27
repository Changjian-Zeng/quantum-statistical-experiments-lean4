import NcRepInverse

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Matrix.Norms.Operator
variable {T S : Type} [Fintype T] [DecidableEq T] [Fintype S]
    {P : Matrix T T ℝ} {e : ℝ}

theorem rep_deviation (P : Matrix T T ℝ) (t : T) : |(∑ i, P t i) - 1| ≤ ‖P - 1‖ := by
  have hs : (∑ i, (P - 1) t i) = (∑ i, P t i) - 1 := by
    simp [Matrix.sub_apply,sum_sub_distrib,Matrix.one_apply]
  rw [← hs]
  exact (abs_sum_le_sum_abs _ _).trans (rep_row_le _ _)

theorem rep_weights (h : ‖P - 1‖ ≤ e) (he : e ≤ 1/16)
    (p : T → S → ℝ) (hp : ∀ i, (∑ j, P i j) + ∑ k, p i k = 1) :
    IsUnit P.det ∧ (∀ t, ∑ i, |P⁻¹ t i| ≤ 2) ∧ (∀ i, ∑ k, p i k ≤ e) ∧
    ∀ t, 7/8 ≤ ∑ i, P⁻¹ t i := by
  obtain ⟨hu,ha,hb⟩ := rep_inverse h (by linarith)
  refine ⟨hu,fun t => (rep_row_le _ t).trans (by linarith),?_,?_⟩
  · intro i
    linarith [(abs_le.mp ((rep_deviation P i).trans h)).1,hp i]
  intro i
  linarith [(abs_le.mp ((rep_deviation _ i).trans ha)).1]

theorem rep_small {γ a : ℝ} {m : ℕ}
    (hg : γ ≤ 1/2) (hh : -Real.log (1-γ) ≤ a/8) (hm : 16 ≤ a*m) :
    Real.exp (-a*m) ≤ 1/16 ∧
    2 * (Real.exp (-a*m) * (((1-γ)⁻¹)^m * Real.exp (a*m/4))) ≤ 3/8 := by
  have he : ((1-γ)⁻¹)^m = Real.exp ((m:ℝ) * -Real.log (1-γ)) := by
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by linarith)]
  constructor
  · rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (a*m)])
  rw [he,← Real.exp_add,← Real.exp_add]
  have hs : -a*m + (m * -Real.log (1-γ) + a*m/4) ≤ -8 := by
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg m)]
  have hq : Real.exp (-8) ≤ 1/8 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 8])
  linarith [(Real.exp_le_exp.mpr hs).trans hq]

end NoncommutingTargetRates
