import TypeCount

noncomputable section
namespace CongruentForms
set_option maxHeartbeats 1200000

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

def reprWord (t : ↥(typeSet J n)) : Fin n → J :=
  Classical.choose (Finset.mem_image.mp t.property)

theorem repr_type (t : ↥(typeSet J n)) : wordType (reprWord t) = t.val :=
  (Classical.choose_spec (Finset.mem_image.mp t.property)).2

theorem type_fiber {M : Type} [AddCommMonoid M] (f : (Fin n → J) → M)
    (same : ∀ a b, wordType a = wordType b → f a = f b) :
    (∑ t : ↥(typeSet J n), multiplicity n t.val • f (reprWord t)) = ∑ a, f a := by
  let p (a : Fin n → J) : ↥(typeSet J n) :=
    ⟨wordType a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  rw [← Finset.sum_fiberwise Finset.univ p f]
  apply Finset.sum_congr rfl
  intro t _
  have ht : (Finset.univ.filter fun a : Fin n → J => p a = t) =
      Finset.univ.filter fun a : Fin n → J => wordType a = t.val := by
    ext a
    simp [Subtype.ext_iff,p]
  rw [ht,multiplicity,← Finset.sum_const]
  refine Finset.sum_congr rfl fun a ha => same _ _ ?_
  exact (repr_type t).trans (Finset.mem_filter.mp ha).2.symm

end CongruentForms
#print axioms CongruentForms.reprWord
#print axioms CongruentForms.repr_type
#print axioms CongruentForms.type_fiber