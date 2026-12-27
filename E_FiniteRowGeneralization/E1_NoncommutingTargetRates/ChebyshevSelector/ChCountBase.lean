import Mathlib

namespace ChebyshevSelector
open Finset

variable {D : Type*} [DecidableEq D] {K L g : ℕ} {A I J U : Finset D}

def countPairs (I : Finset D) (L g : ℕ) : Finset (Finset D × Finset D) :=
  (I.powerset ×ˢ I.powerset).filter fun d =>
    Disjoint d.1 d.2 ∧ d.1.card < L ∧ 1 ≤ d.2.card ∧ d.2.card ≤ g

theorem count_mem {d : Finset D × Finset D} :
    d ∈ countPairs I L g ↔ d.1 ∪ d.2 ⊆ I ∧ Disjoint d.1 d.2 ∧
      d.1.card < L ∧ 1 ≤ d.2.card ∧ d.2.card ≤ g := by
  simp only [countPairs,mem_filter,mem_product,mem_powerset,union_subset_iff]

theorem count_filter (hj : J ⊆ I) (L g : ℕ) :
    countPairs J L g = (countPairs I L g).filter fun d => d.1 ∪ d.2 ⊆ J := by
  ext d
  rw [mem_filter,count_mem,count_mem]
  exact ⟨fun h => ⟨⟨h.1.trans hj,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

theorem count_bound (J : Finset D) (L g : ℕ) : (countPairs J L g).card ≤ 3^J.card := by
  let f : (Finset D × Finset D) → (J → Fin 3) := fun d j =>
    if j.val ∈ d.1 then 1 else if j.val ∈ d.2 then 2 else 0
  have h₁ (d : Finset D × Finset D) (x : D) (hx : x ∈ J) :
      f d ⟨x,hx⟩ = 1 ↔ x ∈ d.1 := by
    by_cases hs : x ∈ d.1 <;> by_cases hr : x ∈ d.2 <;> simp [f,hs,hr]
  have h₂ (d : Finset D × Finset D) (hd : d ∈ countPairs J L g) (x : D) (hx : x ∈ J) :
      f d ⟨x,hx⟩ = 2 ↔ x ∈ d.2 := by
    by_cases hs : x ∈ d.1
    · have hr := disjoint_left.mp (count_mem.mp hd).2.1 hs
      simp [f,hs,hr]
    by_cases hr : x ∈ d.2 <;> simp [f,hs,hr]
  have hi : Set.InjOn f ↑(countPairs J L g) := by
    intro d hd e he eq
    have hm (z : Finset D × Finset D) (hz : z ∈ countPairs J L g) (x : D) (hx : x ∉ J) :
        x ∉ z.1 ∧ x ∉ z.2 := by
      have h : x ∉ z.1 ∪ z.2 := fun h => hx ((count_mem.mp hz).1 h)
      simpa using h
    apply Prod.ext
    · ext x
      by_cases hx : x ∈ J
      · rw [← h₁ d x hx,← h₁ e x hx,eq]
      simp [(hm d hd x hx).1,(hm e he x hx).1]
    ext x
    by_cases hx : x ∈ J
    · rw [← h₂ d hd x hx,← h₂ e he x hx,eq]
    simp [(hm d hd x hx).2,(hm e he x hx).2]
  simpa using card_le_card_of_injOn f
    (t := (univ : Finset (J → Fin 3))) (fun _ _ => mem_univ _) hi

theorem count_multiplicity (ha : A.card ≤ K) (hu : A ⊆ U) :
    ((U.powersetCard K).filter fun J => A ⊆ J).card = (U.card-A.card).choose (K-A.card) := by
  rw [← card_sdiff_of_subset hu,← card_powersetCard]
  refine card_bij (fun J _ => J \ A) ?_ ?_ ?_
  · intro J hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hj
    exact mem_powersetCard.mpr ⟨fun _ hi => mem_sdiff.mpr
      ⟨hj (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩,by rw [card_sdiff_of_subset h,hc]⟩
  · intro J hj V hv h
    have he := congrArg (fun B => B ∪ A) h
    simpa only [sdiff_union_of_subset (mem_filter.mp hj).2,
      sdiff_union_of_subset (mem_filter.mp hv).2] using he
  intro B hb
  obtain ⟨hb,hc⟩ := mem_powersetCard.mp hb
  have hd : Disjoint A B := disjoint_sdiff.mono_right hb
  refine ⟨A ∪ B,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hu (hb.trans sdiff_subset),?_⟩,
    subset_union_left⟩,?_⟩
  · rw [card_union_of_disjoint hd,hc,Nat.add_sub_of_le ha]
  ext x
  by_cases hx : x ∈ A
  · simp [hx,disjoint_left.mp hd hx]
  simp [hx]

theorem count_missed (ha : ¬ A ⊆ U) (K : ℕ) :
    ((U.powersetCard K).filter fun J => A ⊆ J) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro J hj
  obtain ⟨hj,hs⟩ := mem_filter.mp hj
  exact ha (hs.trans (mem_powersetCard.mp hj).1)

end ChebyshevSelector
