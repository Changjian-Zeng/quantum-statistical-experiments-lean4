import ReadingConclusion

noncomputable section
namespace CongruentForms
set_option maxHeartbeats 400000

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} {t : J → ℕ}

omit [Fintype J] in
def wordType (a : Fin n → J) (j : J) : ℕ := (Finset.univ.filter fun i => a i = j).card

def typeSet (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) : Finset (J → ℕ) :=
  Finset.univ.image (wordType (J := J) (n := n))

def multiplicity (n : ℕ) (t : J → ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n → J => wordType a = t).card

theorem type_nonempty (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] (n : ℕ) :
    (typeSet J n).Nonempty := Finset.univ_nonempty.image _

theorem word_type_sum (a : Fin n → J) : (∑ j, wordType a j) = n := by
  simpa [wordType] using Finset.sum_fiberwise Finset.univ a (fun _ => (1:ℕ))

theorem type_sum (ht : t ∈ typeSet J n) : (∑ j, t j) = n := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
  exact word_type_sum a

theorem type_card (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) :
    (typeSet J n).card ≤ (n+1)^Fintype.card J := by
  have bound (t : ↥(typeSet J n)) (j : J) : t.val j ≤ n :=
    (Finset.single_le_sum (f := t.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq
      (type_sum t.property)
  let encode (t : ↥(typeSet J n)) (j : J) : Fin (n+1) := ⟨t.val j,Nat.lt_succ_of_le (bound t j)⟩
  have inj : Function.Injective encode := by
    intro u v h
    exact Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode inj

theorem multiplicity_pos (ht : t ∈ typeSet J n) : 0 < multiplicity n t := by
  obtain ⟨a,ha,e⟩ := Finset.mem_image.mp ht
  exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,e⟩⟩

theorem word_prod {M : Type} [CommMonoid M] (b : J → M) (a : Fin n → J) :
    (∏ i, b (a i)) = ∏ j, b j ^ wordType a j := by
  rw [← Finset.prod_fiberwise Finset.univ a (fun i => b (a i))]
  apply Finset.prod_congr rfl
  intro j _
  rw [wordType,← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => congrArg b (Finset.mem_filter.mp hi).2

theorem type_term (b : J → ℝ) (hb : ∀ j, 0 ≤ b j) {n : ℕ} {t : J → ℕ}
    (ht : t ∈ typeSet J n) :
    (multiplicity n t : ℝ) * (∏ j, b j ^ t j) ≤ (∑ j, b j)^n := by
  obtain ⟨word,_,rfl⟩ := Finset.mem_image.mp ht
  let t := wordType word
  let S := Finset.univ.filter fun a : Fin n → J => wordType a = t
  have e : (multiplicity n t : ℝ) * (∏ j, b j ^ t j) = ∑ a ∈ S, ∏ i, b (a i) := by
    change (S.card:ℝ) * _ = _
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [word_prod,(Finset.mem_filter.mp ha).2]
  rw [e,Fintype.sum_pow]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun a _ _ => Finset.prod_nonneg fun i _ => hb (a i))

end CongruentForms
#print axioms CongruentForms.wordType
#print axioms CongruentForms.typeSet
#print axioms CongruentForms.multiplicity
#print axioms CongruentForms.type_nonempty
#print axioms CongruentForms.word_type_sum
#print axioms CongruentForms.type_sum
#print axioms CongruentForms.type_card
#print axioms CongruentForms.multiplicity_pos
#print axioms CongruentForms.word_prod
#print axioms CongruentForms.type_term
