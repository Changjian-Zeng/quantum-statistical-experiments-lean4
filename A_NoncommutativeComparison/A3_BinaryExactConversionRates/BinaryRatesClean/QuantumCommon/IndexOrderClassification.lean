import QuantumCommon.IndexClassification

/-! Only the first cover must have finitely many members. The separating
alphabet depends on the number of these members, even when the label set
and the second system of requirements are infinite. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 900000

variable {τ E H : Type} [Nonempty τ] [Fintype E] {R : E → Set τ} {S : H → Set τ}

theorem indexMissing_finite (hc : ∀ i, ∃ a, i ∈ R a) (h : ¬ IndexDominates R S) :
    ∃ (b : H) (T : Set τ) (σ : Type) (_f : Fintype σ) (_d : DecidableEq σ)
      (_w : Nonempty σ) (_e : Option σ ≃ T),
      T ⊆ S b ∧ (∀ a, ¬ T ⊆ R a) ∧ Fintype.card σ + 1 ≤ Fintype.card E := by
  classical
  unfold IndexDominates at h
  obtain ⟨b,hn⟩ := not_forall.mp h
  choose w hw ho using fun a => Set.not_subset.mp (not_exists.mp hn a)
  let T := Set.range w
  let : Fintype T := (Set.finite_range w).fintype
  have ht : T ⊆ S b := by
    rintro i ⟨a,rfl⟩
    exact hw a
  have hf : ∀ a, ¬ T ⊆ R a := fun a ha => ho a (ha ⟨a,rfl⟩)
  obtain ⟨a,_⟩ := hc (Classical.arbitrary τ)
  obtain ⟨a',ha'⟩ := hc (w a)
  let u : T := ⟨w a,a,rfl⟩
  let v : T := ⟨w a',a',rfl⟩
  have hn : v ≠ u := fun he => ho a'
    ((show w a' = w a from congrArg Subtype.val he).symm ▸ ha')
  let e := Equiv.optionSubtypeNe u
  refine ⟨b,T,{i : T // i ≠ u},inferInstance,inferInstance,⟨⟨v,hn⟩⟩,e,ht,hf,?_⟩
  rw [← Fintype.card_option,Fintype.card_congr e]
  apply Fintype.card_le_of_surjective (fun a => (⟨w a,a,rfl⟩ : T))
  rintro ⟨i,a,rfl⟩
  exact ⟨a,rfl⟩

theorem indexAcross_gap_any (hc : ∀ i, ∃ a, i ∈ R a) (h : ¬ IndexDominates R S) :
    ∃ (I : Type) (_f : Fintype I) (_d : DecidableEq I),
    Fintype.card I ≤ 2^(Fintype.card E - 1) ∧
    ∀ K : ℕ, 0 < K → ∃ X Y : τ → Sq I,
      (∀ i, State (X i)) ∧ (∀ i, State (Y i)) ∧
      (∀ n, indexAcross R X Y n n ∧ indexAcross R Y X n n) ∧
      (1:ℝ) ∈ eventualRates (indexAcross R X Y) ∧
      (1:ℝ) ∈ eventualRates (indexAcross R Y X) ∧
      (∀ n m, indexAcross S X Y n m → K*m ≤ n) ∧
      1/(K:ℝ) ∈ upperBounds (eventualRates (indexAcross S X Y)) := by
  obtain ⟨b,T,σ,f,d,w,e,ht',hb,hc'⟩ := indexMissing_finite hc h
  refine ⟨σ → Bool,inferInstance,inferInstance,?_,fun K hK => ?_⟩
  · rw [Fintype.card_fun,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨t,ht,hs⟩ := indexBit_amplify σ K
  have g : ∀ n m, indexAcross S (indexBadX e t) (indexBadY e t) n m → K*m ≤ n := by
    intro n m u
    let l : Option σ → S b := fun k => ⟨(e k).val,ht' (e k).property⟩
    have v := indexCovered_subfamily l (indexAcross_restrict u b)
    apply hs n m
    simpa only [l,indexBadX_on,indexBadY_on] using v
  exact ⟨indexBadX e t,indexBadY e t,
    fun i => ⟨indexBadX_pos e ht i,(indexBadX_state e ht i).2⟩,
    fun i => ⟨indexBadY_pos e ht i,(indexBadY_state e ht i).2⟩,
    indexBad_across e hc hb t,(indexBad_rates e hc hb t).1,
    (indexBad_rates e hc hb t).2,g,indexGap_upper hK g⟩

theorem indexAcross_all_blocks_iff (hc : ∀ i, ∃ a, i ∈ R a) :
    IndexDominates R S ↔
      ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (X : τ → Sq I) (Y : τ → Sq J) (n m : ℕ),
        indexAcross R X Y n m → indexAcross S X Y n m := by
  refine ⟨fun hr _ _ _ _ _ _ _ _ _ _ t => indexAcross_mono hr t,fun hall => ?_⟩
  by_contra h
  obtain ⟨I,f,d,_,hg⟩ := indexAcross_gap_any hc h
  obtain ⟨X,Y,_,_,ha,_,_,hb,_⟩ := hg 2 (by decide)
  have hbad := hb 1 1 (hall I I X Y 1 1 (ha 1).1)
  norm_num at hbad

theorem indexAcross_all_rates_iff (hc : ∀ i, ∃ a, i ∈ R a) :
    IndexDominates R S ↔
      ∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (X : τ → Sq I) (Y : τ → Sq J),
        eventualRates (indexAcross R X Y) ⊆ eventualRates (indexAcross S X Y) := by
  refine ⟨fun hr _ _ _ _ _ _ _ _ => indexAcross_mono_rates hr,fun hall => ?_⟩
  by_contra h
  obtain ⟨I,f,d,_,hg⟩ := indexAcross_gap_any hc h
  obtain ⟨X,Y,_,_,_,ha,_,_,hb⟩ := hg 2 (by decide)
  have hbad := hb (hall I I X Y ha)
  norm_num at hbad

/-- For the converse only faithful experiments in bounded dimension are needed. -/
theorem indexAcross_bounded_test_iff (hc : ∀ i, ∃ a, i ∈ R a) :
    IndexDominates R S ↔
      ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ 2^(Fintype.card E - 1) →
        ∀ X Y : τ → Sq I, (∀ i, State (X i)) → (∀ i, State (Y i)) →
        indexAcross R X Y 1 1 → indexAcross S X Y 1 1 := by
  refine ⟨fun hr _ _ _ _ _ _ _ _ t => indexAcross_mono hr t,fun hall => ?_⟩
  by_contra h
  obtain ⟨I,f,d,hd,hg⟩ := indexAcross_gap_any hc h
  obtain ⟨X,Y,hx,hy,ha,_,_,hb,_⟩ := hg 2 (by decide)
  have hbad := hb 1 1 (hall I hd X Y hx hy (ha 1).1)
  norm_num at hbad

end QuantumCommon
