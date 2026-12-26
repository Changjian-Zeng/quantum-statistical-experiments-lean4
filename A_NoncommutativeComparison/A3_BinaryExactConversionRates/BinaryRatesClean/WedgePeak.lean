import WedgeTrace
import PrefixMax

noncomputable section
namespace ExteriorPowers
open SingleSign

theorem wedge_peak {D : Type} [Fintype D] [DecidableEq D] {x : D → ℝ}
    (px : ∀ i, 0 < x i) (e : Fin (Fintype.card D) ≃ D) (m : Antitone (fun i => x (e i)))
    {k : ℕ} (h : k ≤ Fintype.card D) [Nonempty (WedgeIndex D k)] :
    peak (wedgeList x k) = ∏ i : Fin k, x (e (Fin.castLE h i)) := by
  apply le_antisymm
  · apply peak_le
    intro s
    let t : WedgeIndex (Fin (Fintype.card D)) k :=
      ⟨s.val.map e.symm.toEmbedding, by rw [Finset.card_map, s.property]⟩
    have bound := prefix_bound h (fun i => px (e i)) m t
    simpa [wedgeList, t, Finset.prod_map] using bound
  · obtain ⟨t, eq⟩ := prefix_witness h (fun i => x (e i))
    let s : WedgeIndex D k :=
      ⟨t.val.map e.toEmbedding, by rw [Finset.card_map, t.property]⟩
    rw [← eq]
    exact (Finset.prod_map t.val e.toEmbedding x).symm.trans_le (le_peak (wedgeList x k) s)

end ExteriorPowers
#print axioms ExteriorPowers.wedge_peak
