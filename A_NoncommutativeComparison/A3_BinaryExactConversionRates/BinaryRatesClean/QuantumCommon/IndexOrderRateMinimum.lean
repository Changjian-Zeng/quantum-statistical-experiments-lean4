import QuantumCommon.IndexOrderInf

/-! For finite families of downward closed rate sets one member controls
the entire intersection, including feasibility of a shared endpoint. -/

namespace QuantumCommon
open QCert Matrix BlockDiagMemory CatalystCenterPetz
open scoped ENNReal
set_option maxHeartbeats 500000

variable {E : Type} {F G : ℕ → ℕ → Prop}

private theorem indexOrder_dispose (hf : coveredByStable F) {n m k : ℕ}
    (h : F n m) (hk : k ≤ m) : F n k := by
  obtain ⟨A,ha,hf',hs⟩ := hf.2 _ _ h
  exact hs _ _ (ha.down hf' hk)

private theorem indexOrder_decrease (hf : coveredByStable F) {s r : ℝ}
    (hs : s ∈ eventualRates F) (hr : 0 ≤ r) (hle : r ≤ s) : r ∈ eventualRates F := by
  obtain ⟨_,N,hN⟩ := hs
  exact ⟨hr,N,fun n hn => indexOrder_dispose hf (hN n hn)
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)))⟩

theorem indexOrder_rates_chain (hf : coveredByStable F) (hg : coveredByStable G) :
    eventualRates F ⊆ eventualRates G ∨ eventualRates G ⊆ eventualRates F := by
  by_cases h : eventualRates F ⊆ eventualRates G
  · exact Or.inl h
  obtain ⟨r,hr,hn⟩ := Set.not_subset.mp h
  refine Or.inr (fun s hs => indexOrder_decrease hf hr hs.1 ?_)
  exact le_of_not_gt fun hlt => hn (indexOrder_decrease hg hs hr.1 hlt.le)

theorem indexOrder_rates_minimum [Fintype E] [Nonempty E] (H : E → ℕ → ℕ → Prop)
    (hh : ∀ e, coveredByStable (H e))
    (he : ∀ r, r ∈ eventualRates F ↔ ∀ e, r ∈ eventualRates (H e)) :
    ∃ e, eventualRates F = eventualRates (H e) := by
  classical
  have hmin (S : Finset E) (hs : S.Nonempty) :
      ∃ e ∈ S, ∀ f ∈ S, eventualRates (H e) ⊆ eventualRates (H f) := by
    induction S using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | @insert a S ha ih =>
      by_cases h : S.Nonempty
      · obtain ⟨e,hmem,hle⟩ := ih h
        rcases indexOrder_rates_chain (hh e) (hh a) with h' | h'
        · refine ⟨e,Finset.mem_insert_of_mem hmem,fun f hf => ?_⟩
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact h'
          · exact hle f hf
        · refine ⟨a,Finset.mem_insert_self _ _,fun f hf => ?_⟩
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact Set.Subset.rfl
          · exact h'.trans (hle f hf)
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        exact ⟨a,by simp,fun f hf => by simp at hf; subst f; exact Set.Subset.rfl⟩
  obtain ⟨e,_,hle⟩ := hmin Finset.univ Finset.univ_nonempty
  exact ⟨e,Set.ext fun r => ⟨fun hr => (he r).mp hr e,
    fun hr => (he r).mpr fun f => hle f (Finset.mem_univ _) hr⟩⟩

theorem indexOrder_rate_eq (hf : coveredByStable F) (hg : coveredByStable G)
    (he : eventualRates F = eventualRates G) : asymptoticRateOf F = asymptoticRateOf G := by
  rw [rate_eq_floor_of_down hf.1 (indexOrder_dispose hf),
    rate_eq_floor_of_down hg.1 (indexOrder_dispose hg),he]

variable {τ I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype τ] [Nonempty τ] {X : τ → Sq I} {Y : τ → Sq J}

theorem indexAllPairs_rates_min (hx : ∀ i, (X i).trace = 1) (hy : ∀ i, (Y i).trace = 1) :
    ∃ i j, eventualRates (indexAllPairs X Y) = eventualRates (indexPairRelation X Y i j) := by
  obtain ⟨e,h⟩ := indexOrder_rates_minimum (F := indexAllPairs X Y)
    (fun p : τ × τ => indexPairRelation X Y p.1 p.2)
    (fun p => indexPair_covered hx hy p.1 p.2)
    (fun _ => indexAllPairs_rates_iff.trans
      ⟨fun h p => h p.1 p.2,fun h i j => h (i,j)⟩)
  exact ⟨e.1,e.2,h⟩

end QuantumCommon
