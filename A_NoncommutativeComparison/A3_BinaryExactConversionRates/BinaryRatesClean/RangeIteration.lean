import ResidualData

noncomputable section
namespace SphereMoments

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def Approximates (q : E → ℝ) (U V : Submodule ℝ E) : Prop :=
  ∀ y ∈ U, ∀ ε : ℝ, 0 < ε → ∃ v ∈ V, q (y - v) < ε

theorem approximation_iterate {q : E → ℝ} {U V : Submodule ℝ E} (inc : V ≤ U)
    (a : ∀ y ∈ U, ∃ v ∈ V, q (y - v) ≤ q y / 2) : Approximates q U V := by
  intro y hy ε p
  have step (n : ℕ) : ∃ v ∈ V, q (y - v) ≤ q y / 2^n := by
    induction n with
    | zero => exact ⟨0, V.zero_mem, by simp⟩
    | succ n ih =>
      obtain ⟨v, hv, e⟩ := ih
      obtain ⟨w, hw, b⟩ := a _ (U.sub_mem hy (inc hv))
      refine ⟨v + w, V.add_mem hv hw, ?_⟩
      rw [← sub_sub, pow_succ, ← div_div]
      exact b.trans (div_le_div_of_nonneg_right e (by norm_num))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (q y / ε) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨v, hv, e⟩ := step n
  refine ⟨v, hv, e.trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact (div_lt_iff₀ p).mp hn

theorem half_step {C δ a b e f : ℝ} (c : 0 ≤ C) (d : δ^2*C ≤ 1/32)
    (p : 0 < a) (u : 0 ≤ b) (h : b < a/16) (g : e ≤ 2*a+2*b)
    (l : f ≤ 2*b+2*δ^2*(C*e)) : f ≤ a/2 := by
  have first := mul_le_mul_of_nonneg_left g (mul_nonneg (sq_nonneg δ) c)
  have second := mul_le_mul_of_nonneg_right d (show 0 ≤ 2*a+2*b by positivity)
  linarith only [l, first, second, h, p]

end SphereMoments

#print axioms SphereMoments.Approximates
#print axioms SphereMoments.approximation_iterate
#print axioms SphereMoments.half_step
