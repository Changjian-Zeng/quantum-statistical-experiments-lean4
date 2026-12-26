import QuantumSpectral.StrongApproxFrame
import QuantumSpectral.StrongDimension
import QuantumSpectral.StrongClosure

namespace QuantumSpectral

open Set ZeroInterDuality
open scoped Matrix.Norms.Frobenius

variable {m : ℕ} {T : Set (Space m)}

theorem word_frame_relaxed (ht : StateFamily T) (n : ℕ) {C : ℝ} (hC : 1 < C) :
    ∃ p : Fin (Module.finrank ℂ (wordSpan T n)) → ↥T, ∀ Y ∈ T,
      ∃ c : Fin (Module.finrank ℂ (wordSpan T n)) → ℂ, (∀ i, ‖c i‖ ≤ C) ∧
        matTensorPow Y n = ∑ i, c i • matTensorPow (p i).val n := by
  let W := wordSpan T n
  let z (X : ↥T) : W := ⟨matTensorPow X.val n, Submodule.subset_span ⟨X,rfl⟩⟩
  have hc := ht.compact_closure.image (word_continuous n)
  have hclosed : IsClosed (W : Set (Space (m^n))) := W.isClosed_of_finiteDimensional
  have hk := hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hz : range z ⊆ Subtype.val ⁻¹' ((fun Y : Space m => matTensorPow Y n) '' closure T) := by
    rintro _ ⟨X, rfl⟩
    exact ⟨X.val, subset_closure X.property, rfl⟩
  have full : Submodule.span ℂ (range z) = ⊤ := by
    have image : (Submodule.span ℂ (range z)).map W.subtype = W := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [eq_top_iff]
    intro X _
    have hx : X.val ∈ (Submodule.span ℂ (range z)).map W.subtype := by
      rw [image]
      exact X.property
    obtain ⟨Y,hY,e⟩ := hx
    exact (show Y = X from Subtype.ext e) ▸ hY
  obtain ⟨p,hp⟩ := approximate_frame z hk hz full hC
  refine ⟨p,fun Y hY => ?_⟩
  obtain ⟨c,hc',eq⟩ := hp ⟨Y,hY⟩
  refine ⟨c,hc',?_⟩
  have he := congrArg W.subtype eq
  simp only [map_sum, map_smul] at he
  exact he

theorem word_approx_frame (ht : StateFamily T) (n : ℕ) :
    ∃ p : Fin (Module.finrank ℂ (wordSpan T n)) → ↥T, ∀ Y ∈ T,
      ∃ c : Fin (Module.finrank ℂ (wordSpan T n)) → ℂ, (∀ i, ‖c i‖ ≤ 2) ∧
        matTensorPow Y n = ∑ i, c i • matTensorPow (p i).val n :=
  word_frame_relaxed ht n one_lt_two

end QuantumSpectral
