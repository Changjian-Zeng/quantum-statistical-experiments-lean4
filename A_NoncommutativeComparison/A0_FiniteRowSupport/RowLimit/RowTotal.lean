import RowExtend

noncomputable section
namespace RowCompare
set_option maxHeartbeats 1500000
variable {M : Type*} [Products M]
variable {x y p q d r s e : M}

def Orders (a b : M) := {R : M → M → Prop | Law R ∧ ¬ R a b}

theorem upward {a b : M} (S : Set (M → M → Prop)) (hs : S ⊆ Orders a b)
    (chain : IsChain (· ≤ ·) S) (hn : S.Nonempty) :
    ∃ R ∈ Orders a b, ∀ K ∈ S, K ≤ R := by
  obtain ⟨F,hF⟩ := hn
  let R : M → M → Prop := fun i j => ∃ K ∈ S, K i j
  refine ⟨R,⟨?_,?_⟩,fun K hK i j e => ⟨K,hK,e⟩⟩
  · constructor
    · exact fun i => ⟨F,hF,(hs hF).1.refl i⟩
    · rintro i j k ⟨X,hX,u⟩ ⟨Y,hY,v⟩
      rcases chain.total hX hY with e|e
      · exact ⟨Y,hY,(hs hY).1.trans (e _ _ u) v⟩
      exact ⟨X,hX,(hs hX).1.trans u (e _ _ v)⟩
    · rintro i j ⟨X,hX,u⟩ c
      exact ⟨X,hX,(hs hX).1.offset u c⟩
    · intro i j c
      constructor
      · rintro ⟨X,hX,u⟩
        exact ⟨X,hX,((hs hX).1.scale c).mp u⟩
      rintro ⟨X,hX,u⟩
      exact ⟨X,hX,((hs hX).1.scale c).mpr u⟩
  rintro ⟨X,hX,e⟩
  exact (hs hX).2 e

theorem total {R : M → M → Prop} {a b : M} (l : Law R) (h : ¬ R a b) :
    ∃ S : M → M → Prop, Law S ∧ R ≤ S ∧ ¬ S a b ∧ ∀ x y, S x y ∨ S y x := by
  obtain ⟨S,le,⟨k,ne⟩,maximal⟩ := zorn_le_nonempty₀ (Orders a b)
    (fun S hS c t ht => upward S hS c ⟨t,ht⟩) R ⟨l,h⟩
  refine ⟨S,k,le,ne,fun x y => ?_⟩
  have step (i j : M) (bad : ¬ extend S i j a b) : S i j :=
    maximal (y := extend S i j) ⟨extend_law k,bad⟩
      (fun _ _ u => extend_base u) _ _ (extend_pair k)
  by_cases g : extend S x y a b
  · exact .inr (step y x (fun e => ne (intersect k g e)))
  exact .inl (step x y g)

end RowCompare

#print axioms RowCompare.Orders
#print axioms RowCompare.upward
#print axioms RowCompare.total
