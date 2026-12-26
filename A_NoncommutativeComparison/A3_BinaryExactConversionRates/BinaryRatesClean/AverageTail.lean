import PhaseData

noncomputable section

namespace SphereMoments

open Filter Topology CongruentForms CircleLimits

theorem average_tail (D : Type) [Fintype D] [DecidableEq D] {r : ℝ}
    (p : 0 < r) (h : r < 1) :
    Tendsto (fun n : ℕ => sizeAt D n * r ^ n) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ Fintype.card D * r ^ n)
      atTop (𝓝 0) := by
    have s := tendsto_pow_const_mul_const_pow_of_lt_one (Fintype.card D) p.le h
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ r,
      ← mul_assoc, mul_div_cancel_right₀ _ p.ne', zero_div] using
      (s.comp (tendsto_add_atTop_nat 1)).div_const r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro n
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.le n)
  · intro n
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg p.le n)
    rw [sizeAt, Fintype.card_coe]
    exact_mod_cast type_card D n

end SphereMoments

#print axioms SphereMoments.average_tail
