import PreparationGap

noncomputable section
namespace GramPreparation
open InnerProductSpace Module GroupSampling
open scoped InnerProductSpace ComplexOrder

variable {I D E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype I] [Fintype D] [FiniteDimensional ℂ E]
  {A : D → I → E} {w : I → ℝ} {Y : E →L[ℂ] E}

theorem gram_preparation (h : SideBound A 1) (hw : ∀ i, 0 ≤ w i)
    (hy : 0 ≤ Y) (tr : LinearMap.trace ℂ E Y.toLinearMap = 1)
    (le : columnOutput A w ≤ ((∑ i, w i : ℝ) : ℂ) • Y) :
    ∃ v : Fin (finrank ℂ E) → E, (∑ l, ‖v l‖^2 = 1) ∧
      (∑ i, (w i : ℂ) • ((∑ d, rankOne ℂ (A d i) (A d i)) +
        ((1 - ∑ d, ‖A d i‖^2 : ℝ) : ℂ) • ∑ l, rankOne ℂ (v l) (v l))) =
        ((∑ i, w i : ℝ) : ℂ) • Y := by
  obtain ⟨v,hv,e⟩ := normalized_preparation hy tr (sub_nonneg.mpr le)
    (missing_nonneg h hw) (output_trace_gap A w tr)
  refine ⟨v,hv,?_⟩
  rw [weighted_output,e,add_sub_cancel]

end GramPreparation
