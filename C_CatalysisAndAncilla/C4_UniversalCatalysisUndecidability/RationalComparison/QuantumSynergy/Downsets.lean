import MultiHypCatalysis.SynergyPhaseHierarchy

/-! Realizable families of subsets carrying a common spanning word. -/
noncomputable section
namespace QuantumSynergy
open MultiHypCatalysis
variable {h m r : ℕ}

abbrev Family (r : ℕ) := Finset (Finset (Fin r))

def Realized (h : ℕ) (U : Family r) : Prop :=
  ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
    (∀ a, IsPairwiseNonOrthogonal (K a)) ∧
    (∀ D, HasCommonSpanningWord K D ↔ D ∈ U)

def LowerFamily (U : Family r) : Prop :=
  ∅ ∈ U ∧ ∀ {D E : Finset (Fin r)}, D ⊆ E → E ∈ U → D ∈ U

def facets (U : Family r) : Family r := by
  classical
  exact U.filter (fun D => ∀ E ∈ U, D ⊆ E → D = E)

theorem facet_iff (U : Family r) (D : Finset (Fin r)) :
    D ∈ facets U ↔ D ∈ U ∧ ∀ E ∈ U, D ⊆ E → D = E := by
  classical
  exact Finset.mem_filter

theorem facet_above (U : Family r) (D : Finset (Fin r)) (hd : D ∈ U) :
    ∃ E ∈ facets U, D ⊆ E := by
  classical
  let V := U.filter (fun E => D ⊆ E)
  obtain ⟨E, he, best⟩ := Finset.exists_max_image V Finset.card
    ⟨D, Finset.mem_filter.mpr ⟨hd, Finset.Subset.refl D⟩⟩
  obtain ⟨hE, sub⟩ := Finset.mem_filter.mp he
  refine ⟨E, (facet_iff U E).mpr ⟨hE, ?_⟩, sub⟩
  exact fun F hF hf => Finset.eq_of_subset_of_card_le hf
    (best F (Finset.mem_filter.mpr ⟨hF, sub.trans hf⟩))

theorem enumerate_facets (U : Family r) (hl : LowerFamily U)
    (bound : (facets U).card ≤ m) :
    ∃ F : Fin m → Finset (Fin r), ∀ D, D ∈ U ↔ ∃ i, D ⊆ F i := by
  classical
  obtain ⟨E,hE,_⟩ := facet_above U ∅ hl.1
  let A := ↥(facets U)
  let e : A ≃ Fin (facets U).card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let f : Fin m → A := fun i =>
    if h : i.val < (facets U).card then e.symm ⟨i.val,h⟩ else ⟨E,hE⟩
  refine ⟨fun i => (f i).val, fun D => ⟨?_,?_⟩⟩
  · intro hD
    obtain ⟨G,hG,sub⟩ := facet_above U D hD
    let g : A := ⟨G,hG⟩
    let i := Fin.castLE bound (e g)
    have eq : f i = g := by
      dsimp only [i,f,Fin.val_castLE]
      rw [dite_eq_left (e g).isLt]
      exact e.symm_apply_apply _
    exact ⟨i, by change D ⊆ (f i).val; rw [eq]; exact sub⟩
  · rintro ⟨i,sub⟩
    exact hl.2 sub ((facet_iff U _).mp (f i).property).1

theorem word_facets {d : Fin r → ℕ} (K : (a : Fin r) → Experiment h (d a))
    (U : Family r) (spec : ∀ D, HasCommonSpanningWord K D ↔ D ∈ U) :
    facets U = maximalSpanningSubsets K := by
  ext D
  rw [facet_iff, mem_maximalSpanningSubsets_iff, IsMaximalSpanningSubset]
  simp only [spec]

theorem realized_lower (U : Family r) (hr : Realized h U) : LowerFamily U := by
  obtain ⟨d,K,_,spec⟩ := hr
  exact ⟨(spec _).mp (hasCommonSpanningWord_empty K),
    fun {_ _} sub mem => (spec _).mp (hasCommonSpanningWord_mono sub ((spec _).mpr mem))⟩

theorem two_family (U : Family r) : Realized 2 U ↔ U = Finset.univ := by
  constructor
  · rintro ⟨d,K,hp,spec⟩
    have hn (a) : Matrix.trace (K a 0 * K a 1) ≠ 0 := by
      intro z
      have hpos := (hp a).2.2 0 1
      rw [z] at hpos
      exact (lt_irrefl 0) hpos
    exact Finset.eq_univ_of_forall fun D =>
      (spec D).mp ((h2_universal_spanning_word K hn).2.2.1 D)
  · rintro rfl
    refine ⟨fun _ => 1, fun _ => trivialOneDimExp 2, ?_, ?_⟩
    · intro a
      refine ⟨Nat.zero_lt_one, fun i => ⟨isPSD_one _, ?_⟩, ?_⟩
      · simp [trivialOneDimExp]
      · intro i j
        simp [trivialOneDimExp]
    · intro D
      exact ⟨fun _ => Finset.mem_univ _, fun _ =>
        ⟨_, isSpanningWord_finRange 2, fun _ _ => by
          rw [matWordProd_trivialOneDimExp]; exact one_ne_zero⟩⟩

theorem many_family (hh : 5 ≤ h) (U : Family r) :
    Realized h U ↔ LowerFamily U :=
  ⟨fun hU => realized_lower U hU,
    fun hl => h_ge_five_complete_downward_closed_realization hh r U hl.1 hl.2⟩

end QuantumSynergy
