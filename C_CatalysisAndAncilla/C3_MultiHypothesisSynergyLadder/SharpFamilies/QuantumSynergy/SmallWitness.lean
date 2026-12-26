import QuantumSynergy.Sharp

/-! A set outside a downward closed family contains a witness with
at most one representative per maximal member. -/
namespace QuantumSynergy

theorem small_witness {r : ℕ} (U : Family r) (low : LowerFamily U)
    (D : Finset (Fin r)) (bad : D ∉ U) :
    ∃ E : Finset (Fin r), E ⊆ D ∧ E.card ≤ (facets U).card ∧ E ∉ U := by
  classical
  have outside (F : ↥(facets U)) : ∃ a ∈ D, a ∉ F.val := by
    by_contra! sub
    exact bad (low.2 sub ((facet_iff U F.val).mp F.property).1)
  choose pick inside avoid using outside
  let E := (facets U).attach.image pick
  refine ⟨E, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp ha
    exact inside F
  · exact Finset.card_image_le.trans Finset.card_attach.le
  · intro he
    obtain ⟨G, hg, sub⟩ := facet_above U E he
    let F : ↥(facets U) := ⟨G, hg⟩
    exact avoid F (sub (Finset.mem_image.mpr ⟨F, Finset.mem_attach _ _, rfl⟩))

end QuantumSynergy
