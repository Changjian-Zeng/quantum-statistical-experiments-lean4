import QuantumSynergy.Extremal

/-! Two families agree on every proper subset. Only the full set
distinguishes them by the existence of a common spanning word. -/
namespace QuantumSynergy
open MultiHypCatalysis

private theorem realize_minimal {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a))
    (valid : ∀ a, IsPairwiseNonOrthogonal (K a)) (minimal : IsMinimalAllWaySynergy K) :
    Realized h (Finset.univ.erase (Finset.univ : Finset (Fin r))) := by
  refine ⟨d, K, valid, fun D => ?_⟩
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨?_, minimal.1 D⟩
  rintro word rfl
  exact minimal.2 word

theorem low_three : Realized 3 (Finset.univ.erase (Finset.univ : Finset (Fin 3))) := by
  obtain ⟨d,K,valid,minimal,_,_⟩ := three_sharp
  exact realize_minimal K valid minimal

theorem low_four : Realized 4 (Finset.univ.erase (Finset.univ : Finset (Fin 24))) := by
  obtain ⟨d,K,valid,minimal,_,_⟩ := four_sharp
  exact realize_minimal K valid minimal

theorem low_many (h r : ℕ) (hh : 5 ≤ h) (hr : 0 < r) :
    Realized h (Finset.univ.erase (Finset.univ : Finset (Fin r))) := by
  obtain ⟨d,K,valid,minimal,_⟩ := h_ge_five_unbounded_minimal_synergy hh hr
  exact realize_minimal K valid minimal

theorem all_good {h r : ℕ} (hh : 3 ≤ h) : Realized h (Finset.univ : Family r) := by
  have lower : LowerFamily (Finset.univ : Family r) :=
    ⟨Finset.mem_univ _, fun {_ _} _ _ => Finset.mem_univ _⟩
  have bound : (facets (Finset.univ : Family r)).card ≤ 1 := by
    have sub : facets (Finset.univ : Family r) ⊆ {Finset.univ} := by
      intro D hd
      exact Finset.mem_singleton.mpr
        (((facet_iff _ D).mp hd).2 _ (Finset.mem_univ _) (Finset.subset_univ D))
    simpa using Finset.card_le_card sub
  rcases (show h = 3 ∨ h = 4 ∨ 5 ≤ h by omega) with rfl|rfl|many
  · exact (three_family _).mpr ⟨lower, bound.trans (by decide)⟩
  · exact (four_family _).mpr ⟨lower, bound.trans (by decide)⟩
  · exact (many_family many _).mpr lower

end QuantumSynergy
