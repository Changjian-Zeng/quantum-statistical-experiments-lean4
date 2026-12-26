import QuantumSpectral.Multiplicative
import QuantumSpectral.PriorsCompact
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Exact finite representation of a compactly supported vector expectation. -/
namespace QuantumSpectral
open MeasureTheory Set Filter

theorem atomic_barycenter {K E : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] [Nonempty K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ProbabilityMeasure K) (F : K → E) (hf : Continuous F) :
    ∃ n : ℕ, n ≤ Module.finrank ℝ E + 1 ∧
      ∃ p : Fin n → K, ∃ w : Fin n → ℝ, Prior w ∧
        (∫ x, F x ∂(μ : Measure K)) = ∑ i, w i • F (p i) := by
  classical
  have hi : Integrable F (μ : Measure K) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have mem : (∫ x, F x ∂(μ : Measure K)) ∈ convexHull ℝ (range F) := by
    apply (convex_convexHull ℝ _).integral_mem (compact_hull (isCompact_range hf)).isClosed _ hi
    exact Eventually.of_forall fun x => subset_convexHull ℝ _ (mem_range_self x)
  obtain ⟨ι,fi,z,w,hz,ind,pos,one,total⟩ := eq_pos_convex_span_of_mem_convexHull mem
  have card : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
    ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  choose p hp using (fun i => show ∃ x, F x = z i from hz (mem_range_self i))
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨_,card,p ∘ e,w ∘ e,⟨fun i => (pos _).le,(e.sum_comp w).trans one⟩,?_⟩
  simp only [Function.comp_apply, hp]
  exact ((e.sum_comp (fun i => w i • z i)).trans total).symm

end QuantumSpectral
