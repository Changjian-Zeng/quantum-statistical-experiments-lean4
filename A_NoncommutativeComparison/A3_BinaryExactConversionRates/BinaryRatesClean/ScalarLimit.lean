import TiltSpace

noncomputable section
namespace CircleLimits
open Real

theorem scalar_limit {I : Type*} {a : ℝ} {f : I → ℝ} (ha : 0 < a)
    (pos : ∀ i, 0 < f i)
    (h : ∀ ε : ℝ, 0 < ε → ∃ i, log (f i) < -log a + ε) :
    ∃ z ∈ closure (Set.range f), a * z ≤ 1 := by
  let z := sInf (Set.range f)
  have ne : (Set.range f).Nonempty := by
    obtain ⟨i, _⟩ := h 1 one_pos
    exact ⟨f i, Set.mem_range_self i⟩
  have bd : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (pos i).le
  refine ⟨z, csInf_mem_closure ne bd, ?_⟩
  by_contra! bad
  have hp := pos_of_mul_pos_right (zero_lt_one.trans bad) ha.le
  have gap := log_pos bad
  rw [log_mul ha.ne' hp.ne'] at gap
  obtain ⟨i, hi⟩ := h _ gap
  have low : z ≤ f i := csInf_le bd (Set.mem_range_self i)
  linarith [log_le_log hp low]

end CircleLimits

#print axioms CircleLimits.scalar_limit
