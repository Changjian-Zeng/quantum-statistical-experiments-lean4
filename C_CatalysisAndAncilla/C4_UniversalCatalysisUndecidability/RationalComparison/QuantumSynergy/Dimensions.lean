import QuantumSynergy.FamilyRealization

/-! Exact local dimensions for the direct sum construction.
The size depends on incidence at each vertex. -/
noncomputable section
namespace QuantumSynergy
open MultiHypCatalysis

variable {h m L r : ℕ}

private theorem indexed_blocks (hh : 3 ≤ h) (X : Fin m → Experiment h L)
    (valid : ∀ i, IsValidExperiment (X i)) (S : Finset (Fin m)) :
    ∃ (n : ℕ) (Y : Experiment h n), n = h + L * S.card ∧ IsPairwiseNonOrthogonal Y ∧
      ∀ w, IsSpanningWord w →
        (matWordProd Y w ≠ 0 ↔ ∃ i ∈ S, matWordProd (X i) w ≠ 0) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨h, missingOneMarkerExp h, by simp,
      isPairwiseNonOrthogonal_missingOneMarkerExp hh, ?_⟩
    intro w hw
    simp [matWordProd_missingOneMarkerExp_eq_zero_of_spanning hw]
  | @insert i S fresh ih =>
    obtain ⟨n, Y, size, good, lang⟩ := ih
    refine ⟨L + n, expDirectSum (X i) Y, ?_,
      isPairwiseNonOrthogonal_expDirectSum_right (valid i) good, ?_⟩
    · rw [Finset.card_insert_of_notMem fresh, Nat.mul_succ, size, Nat.add_comm L, Nat.add_assoc]
    · intro w hw
      have ne : w ≠ [] := by
        rintro rfl
        exact List.not_mem_nil (hw ⟨0, by omega⟩)
      rw [matWordProd_expDirectSum_ne_zero_iff _ _ ne, lang w hw]
      simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Each incident face contributes one block. -/
theorem realize_facets_dimension (hh : 3 ≤ h) (hm : 0 < m)
    (X : Fin m → Experiment h L) (valid : ∀ i, IsValidExperiment (X i))
    (existsWord : ∀ i, HasSpanningWord (X i))
    (apart : ∀ i j, i ≠ j → ∀ w, IsSpanningWord w →
      matWordProd (X i) w ≠ 0 → matWordProd (X j) w ≠ 0 → False)
    (F : Fin m → Finset (Fin r)) :
    ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
      (∀ a, IsPairwiseNonOrthogonal (K a)) ∧
      (∀ D, HasCommonSpanningWord K D ↔ ∃ i, D ⊆ F i) ∧
      (∀ a, d a = h + L * (Finset.univ.filter fun i => a ∈ F i).card) ∧
      (∀ a, d a ≤ h + L * m) := by
  classical
  let S (a : Fin r) := Finset.univ.filter fun i => a ∈ F i
  choose d K size good lang using fun a => indexed_blocks hh X valid (S a)
  refine ⟨d, K, good, ?_, size, ?_⟩
  · intro D
    constructor
    · rintro ⟨w, hw, all⟩
      by_cases empty : D = ∅
      · exact ⟨⟨0, hm⟩, by simp [empty]⟩
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨i, _, hi⟩ := (lang a w hw).mp (all a ha)
      refine ⟨i, ?_⟩
      intro b hb
      obtain ⟨j, hj, accepted⟩ := (lang b w hw).mp (all b hb)
      have eq : i = j := by
        by_contra ne
        exact apart i j ne w hw hi accepted
      rw [eq]
      exact (Finset.mem_filter.mp hj).2
    · rintro ⟨i, hi⟩
      obtain ⟨w, hw, accepted⟩ := existsWord i
      exact ⟨w, hw, fun a ha => (lang a w hw).mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ha⟩, accepted⟩⟩
  · intro a
    rw [size]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left L (by
      simpa using Finset.card_le_univ (S a))) _

/-- For the boundary of a simplex, each vertex occurs in all faces
except the one obtained by removing that vertex. -/
theorem realize_boundary_dimension (hh : 3 ≤ h) (hm : 0 < m)
    (X : Fin m → Experiment h L) (valid : ∀ i, IsValidExperiment (X i))
    (existsWord : ∀ i, HasSpanningWord (X i))
    (apart : ∀ i j, i ≠ j → ∀ w, IsSpanningWord w →
      matWordProd (X i) w ≠ 0 → matWordProd (X j) w ≠ 0 → False) :
    ∃ (d : Fin m → ℕ) (K : (a : Fin m) → Experiment h (d a)),
      (∀ a, IsPairwiseNonOrthogonal (K a)) ∧ IsMinimalAllWaySynergy K ∧
      (∀ a, d a = h + L * (m - 1)) := by
  obtain ⟨d,K,good,spec,size,_⟩ := realize_facets_dimension hh hm X valid existsWord apart
    (fun i => Finset.univ.erase i)
  refine ⟨d,K,good,⟨?_,?_⟩,?_⟩
  · intro D proper
    obtain ⟨i, hi⟩ : ∃ i, i ∉ D := by
      by_contra! h
      exact proper (Finset.eq_univ_of_forall h)
    refine (spec D).mpr ⟨i, fun a ha => Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    rintro rfl
    exact hi ha
  · intro all
    obtain ⟨i, sub⟩ := (spec _).mp all
    exact Finset.notMem_erase i _ (sub (Finset.mem_univ i))
  · intro a
    have eq : (Finset.univ.filter fun i => a ∈ Finset.univ.erase i) =
        Finset.univ.erase a := by
      ext j
      simp [ne_comm]
    rw [size, eq, Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp

end QuantumSynergy
