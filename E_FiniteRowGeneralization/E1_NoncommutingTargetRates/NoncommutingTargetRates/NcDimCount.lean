import NcDimEntropy

namespace NoncommutingTargetRates
open Finset Real
variable {m g : ℕ} {w M ρ : ℝ}

def smallSets (m g : ℕ) := (univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ g)

theorem mem_smallSets {S : Finset (Fin m)} : S ∈ smallSets m g ↔ S.card ≤ g := by
  simp [smallSets]

theorem dim_sets (m g : ℕ) (w : ℝ) :
    ∑ S ∈ smallSets m g, w^S.card = DimSeries m g w := by
  have hh : ∀ S ∈ smallSets m g, S.card ∈ range (g+1) :=
    fun S hs => mem_range.mpr (Nat.lt_succ_of_le (mem_smallSets.mp hs))
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun j hj => ?_
  have he : (smallSets m g).filter (fun S => S.card = j) =
      powersetCard j (univ : Finset (Fin m)) := by
    ext S
    simp only [mem_filter,mem_smallSets,mem_powersetCard,subset_univ,true_and]
    exact and_iff_right_of_imp (fun h => h ▸ Nat.le_of_lt_succ (mem_range.mp hj))
  rw [he]
  calc
    _ = ∑ _ ∈ powersetCard j (univ : Finset (Fin m)), w^j :=
      sum_congr rfl fun S hs => by rw [(mem_powersetCard.mp hs).2]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

theorem dim_series_pair (m g : ℕ) (hw : 0 ≤ w) :
    DimSeries m (g+g) w ≤ (DimSeries m g w)^2 := by
  let V := smallSets m g
  have hh : ∀ p ∈ V ×ˢ V, p.1 ∪ p.2 ∈ smallSets m (g+g) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact mem_smallSets.mpr ((card_union_le _ _).trans
      (Nat.add_le_add (mem_smallSets.mp h₁) (mem_smallSets.mp h₂)))
  rw [← dim_sets,← dim_sets,sq,sum_mul_sum,← sum_product',← sum_fiberwise_of_maps_to hh]
  refine sum_le_sum fun S hs => ?_
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq (min_le_right g S.card)
  have h := mem_smallSets.mp hs
  have hm : (A,S \ A) ∈ (V ×ˢ V).filter (fun p => p.1 ∪ p.2 = S) := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_smallSets.mpr (by dsimp; omega),?_⟩,
      union_sdiff_of_subset ha⟩
    apply mem_smallSets.mpr
    dsimp only
    rw [card_sdiff_of_subset ha]
    omega
  have hpow : w^S.card = w^A.card * w^(S \ A).card := by
    rw [← pow_add,card_sdiff_of_subset ha,Nat.add_sub_of_le (card_le_card ha)]
  rw [hpow]
  exact single_le_sum (f := fun p => w^p.1.card * w^p.2.card)
    (fun _ _ => by positivity) hm

end NoncommutingTargetRates
