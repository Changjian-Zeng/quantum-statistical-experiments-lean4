import NcDimZero

namespace NoncommutingTargetRates
open Finset Matrix
variable {m g : ℕ} {D I O : Type} [DecidableEq D]

scoped notation "DimLow" => (fun (m : ℕ) (D : Type) [DecidableEq D] (g : ℕ) =>
  Submodule.span ℂ (Set.ofPred (fun K : Matrix (Fin m → D) (Fin m → D) ℂ =>
    ∃ S : Finset (Fin m), Finset.card S ≤ g ∧ SlotsOn S K)))

scoped notation "DimBi" => (fun {m : ℕ} {D : Type}
    (A B : Matrix (Fin m → D) (Fin m → D) ℂ) (z : Fin m → SlotPair D) =>
  A (fun j => Prod.fst (Prod.fst (z j))) (fun j => Prod.fst (Prod.snd (z j))) *
    star (B (fun j => Prod.snd (Prod.fst (z j))) (fun j => Prod.snd (Prod.snd (z j)))))

variable {S T : Finset (Fin m)} {A B : Matrix (Fin m → D) (Fin m → D) ℂ}

theorem SlotsOn.dim_low (ha : SlotsOn S A) (hs : S.card ≤ g) : A ∈ DimLow m D g :=
  Submodule.subset_span ⟨S,hs,ha⟩

variable [Fintype D]

theorem dim_local_zero (a : D) (w : Fin m → Letter D) (ha : SlotsOn S A) (hb : SlotsOn T B)
    (hw : S.card + T.card < (dimSupport w).card) :
    DimTransform a w (DimBi A B) = 0 := by
  have hn : ¬ dimSupport w ⊆ S ∪ T := fun h =>
    hw.not_ge ((card_le_card h).trans (card_union_le _ _))
  obtain ⟨j,hj,h⟩ := not_subset.mp hn
  refine dim_zero_at a w j hj _ ?_
  intro z hz he
  obtain ⟨c,hc⟩ := dim_slots_off ha j (fun h' => h (mem_union_left _ h'))
    (fun x k => (z x k).1.1) (fun x k => (z x k).2.1)
    (fun x y k hk => by rw [he x y k hk]) (fun x y k hk => by rw [he x y k hk]) a
  obtain ⟨b,hb⟩ := dim_slots_off hb j (fun h' => h (mem_union_right _ h'))
    (fun x k => (z x k).1.2) (fun x k => (z x k).2.2)
    (fun x y k hk => by rw [he x y k hk]) (fun x y k hk => by rw [he x y k hk]) a
  refine ⟨c * star b,fun x => ?_⟩
  dsimp only at hc hb ⊢
  rw [hc,hb,hz]
  by_cases h₁ : x.1.1 = x.2.1 <;> by_cases h₂ : x.1.2 = x.2.2 <;>
    simp [h₁,h₂,Prod.ext_iff]

theorem dim_low_zero (a : D) (w : Fin m → Letter D) (ha : A ∈ DimLow m D g)
    (hb : B ∈ DimLow m D g) (hw : g+g < (dimSupport w).card) :
    DimTransform a w (DimBi A B) = 0 := by
  refine Submodule.span_induction₂ (R := ℂ)
    (p := fun X Y _ _ => DimTransform a w (DimBi X Y) = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro X Y ⟨S,hs,hx⟩ ⟨T,ht,hy⟩
    exact dim_local_zero a w hx hy ((Nat.add_le_add hs ht).trans_lt hw)
  · intro Y _
    simp
  · intro X _
    simp
  · intro X Y Z _ _ _ hx hy
    dsimp only at hx hy ⊢
    simp only [Matrix.add_apply,add_mul,sum_add_distrib,hx,hy,zero_add]
  · intro X Y Z _ _ _ hy hz
    dsimp only at hy hz ⊢
    simp only [Matrix.add_apply,star_add,mul_add,add_mul,sum_add_distrib,hy,hz,zero_add]
  · intro c X Y _ _ h
    dsimp only at h ⊢
    simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,← mul_sum] at h ⊢
    rw [h,mul_zero]
  · intro c X Y _ _ h
    dsimp only at h ⊢
    simp only [Matrix.smul_apply,smul_eq_mul,star_mul]
    convert congrArg (star c * ·) h using 1
    · rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · rw [mul_zero]

end NoncommutingTargetRates
