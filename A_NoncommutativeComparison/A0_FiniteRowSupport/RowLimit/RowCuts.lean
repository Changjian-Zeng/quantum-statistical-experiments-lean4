import RowMonotone

noncomputable section
namespace RowCompare
set_option maxHeartbeats 1500000
variable {M : Type*} [Products M]
variable {x y p q d r s e : M}

def Breach (R : M → M → Prop) (x y : M) (v : ℝ) : Prop :=
  ∃ n m : ℕ, 0 < m ∧ (n:ℝ) < m * v ∧ R (y^m) (x^n)

def Cuts (x y : M) (v : ℝ) := {R : M → M → Prop | Law R ∧ R 1 x ∧ ¬ Breach R x y v}

theorem cut_union {v : ℝ} (S : Set (M → M → Prop)) (hs : S ⊆ Cuts x y v)
    (chain : IsChain (· ≤ ·) S) (hn : S.Nonempty) :
    ∃ R ∈ Cuts x y v, ∀ K ∈ S, K ≤ R := by
  obtain ⟨F,hF⟩ := hn
  let R : M → M → Prop := fun i j => ∃ K ∈ S, K i j
  refine ⟨R,⟨?_,⟨F,hF,(hs hF).2.1⟩,?_⟩,fun K hK i j e => ⟨K,hK,e⟩⟩
  · constructor
    · exact fun i => ⟨F,hF,(hs hF).1.refl i⟩
    · rintro i j k ⟨X,hX,u⟩ ⟨Y,hY,w⟩
      rcases chain.total hX hY with e|e
      · exact ⟨Y,hY,(hs hY).1.trans (e _ _ u) w⟩
      exact ⟨X,hX,(hs hX).1.trans u (e _ _ w)⟩
    · rintro i j ⟨X,hX,u⟩ c
      exact ⟨X,hX,(hs hX).1.offset u c⟩
    · intro i j c
      constructor
      · rintro ⟨X,hX,u⟩
        exact ⟨X,hX,((hs hX).1.scale c).mp u⟩
      rintro ⟨X,hX,u⟩
      exact ⟨X,hX,((hs hX).1.scale c).mpr u⟩
  rintro ⟨n,m,hm,lt,X,hX,le⟩
  exact (hs hX).2.2 ⟨n,m,hm,lt,le⟩

theorem cut_intersect {R : M → M → Prop} {v : ℝ} (l : Law R) (unit : R 1 x)
    (h : Breach (extend R p q) x y v) (k : Breach (extend R q p) x y v) :
    Breach R x y v := by
  obtain ⟨n,m,hm,lt,e⟩ := h
  obtain ⟨a,b,hb,ls,f⟩ := k
  let u := max (n*b) (a*m)
  refine ⟨u,m*b,Nat.mul_pos hm hb,?_,intersect (x := p) (y := q) l ?_ ?_⟩
  · simp only [u,Nat.cast_max,Nat.cast_mul]
    exact max_lt (by nlinarith [mul_lt_mul_of_pos_right lt (show (0:ℝ) < b by positivity)])
      (by nlinarith [mul_lt_mul_of_pos_right ls (show (0:ℝ) < m by positivity)])
  · rw [pow_mul]
    refine (extend_law l).trans (order_power (extend_law l) e b) ?_
    rw [← pow_mul]
    exact extend_base (order_index l unit (le_max_left _ _))
  rw [Nat.mul_comm m b,pow_mul]
  refine (extend_law l).trans (order_power (extend_law l) f m) ?_
  rw [← pow_mul]
  exact extend_base (order_index l unit (le_max_right _ _))

theorem total_cut {R : M → M → Prop} {v : ℝ} (l : Law R) (unit : R 1 x)
    (h : ¬ Breach R x y v) :
    ∃ S : M → M → Prop, Law S ∧ R ≤ S ∧ ¬ Breach S x y v ∧ ∀ i j, S i j ∨ S j i := by
  obtain ⟨S,le,⟨k,e,ne⟩,maximal⟩ := zorn_le_nonempty₀ (Cuts x y v)
    (fun C hC c t ht => cut_union C hC c ⟨t,ht⟩) R ⟨l,unit,h⟩
  refine ⟨S,k,le,ne,fun i j => ?_⟩
  have step (a b : M) (bad : ¬ Breach (extend S a b) x y v) : S a b :=
    maximal (y := extend S a b) ⟨extend_law k,extend_base e,bad⟩
      (fun _ _ u => extend_base u) _ _ (extend_pair k)
  by_cases g : Breach (extend S i j) x y v
  · exact .inr (step j i (fun t => ne (cut_intersect k e g t)))
  exact .inl (step i j g)

end RowCompare

#print axioms RowCompare.Breach
#print axioms RowCompare.Cuts
#print axioms RowCompare.cut_union
#print axioms RowCompare.cut_intersect
#print axioms RowCompare.total_cut
