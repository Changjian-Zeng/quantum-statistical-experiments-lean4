import PreparedRemainder

noncomputable section
namespace GramRemainder
open GroupSampling Module InnerProductSpace
open scoped InnerProductSpace

variable {I D L E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype D] [Fintype L] [DecidableEq I] [FiniteDimensional ℂ E]
  {A : D → I → E}

theorem gram_remainder (h : SideBound A 1) {v : L → E} (hv : ∑ l, ‖v l‖^2 = 1) :
    ∃ Q : I × L → I → E,
      (∀ i j, (∑ d, ⟪A d i,A d j⟫_ℂ) + ∑ q, ⟪Q q i,Q q j⟫_ℂ =
        if i = j then 1 else 0) ∧
      (∀ q, finrank ℂ (Submodule.span ℂ (Set.range (Q q))) ≤ 1) ∧
      (∀ i, ∑ q, rankOne ℂ (Q q i) (Q q i) =
        ((1 - ∑ d, ‖A d i‖^2 : ℝ) : ℂ) • ∑ l, rankOne ℂ (v l) (v l)) := by
  obtain ⟨U,e⟩ := gram_coefficients h
  refine ⟨prepared U v,fun i j => ?_,prepared_rank U v,fun i => ?_⟩
  · rw [prepared_inner U hv]
    exact e i j
  exact prepared_output (A := A) v i ((e i i).trans (ite_eq_left rfl))

end GramRemainder
