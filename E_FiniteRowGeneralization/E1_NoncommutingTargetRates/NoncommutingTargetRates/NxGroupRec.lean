import NxGroupBase

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Classical Matrix.Norms.Operator
variable {T : Type} [Preorder T] [Fintype T] [DecidableEq T]
    {p : T → (Unit ⊕ T) → ℝ} {e : ℝ}

variable (A : T → Type) (good : ∀ i, A i → Prop) (eqn : T → (∀ i, A i) → Prop)

def GroupStep : Prop :=
  ∀ (r : T) (low : ∀ j : GroupBelow r, A j.val),
    (∀ j, good j.val (low j)) →
    ∃ block : ∀ i : GroupRows r, A i.val,
      (∀ i, good i.val (block i)) ∧
      ∀ full : ∀ i, A i, (∀ j, full j.val = low j) → (∀ i, full i.val = block i) →
        ∀ i : GroupRows r, eqn i.val full

def GroupPartial (s : Finset T) : Prop :=
  ∃ values : ∀ j : ↥s, A j.val, (∀ j, good j.val (values j)) ∧
    ∀ full : ∀ i, A i, (∀ j, full j.val = values j) → ∀ i ∈ s, eqn i full

omit [Fintype T] [DecidableEq T] in
theorem group_extend (hs : GroupStep A good eqn) (s : Finset T)
    (hc : ∀ i ∈ s, ∀ j, j ≤ i → j ∈ s) (r : T) (hr : Maximal (fun j => j ∈ s) r)
    (hp : GroupPartial A good eqn (s.filter fun i => ¬r ≤ i)) :
    GroupPartial A good eqn s := by
  let t := s.filter fun i => ¬r ≤ i
  obtain ⟨v,hv,hve⟩ := hp
  have hl (j : GroupBelow r) : j.val ∈ t :=
    mem_filter.mpr ⟨hc r hr.1 _ j.property.le,not_le_of_gt j.property⟩
  have hgroup (i : GroupRows r) : i.val ∈ s := hc r hr.1 _ i.property.1
  let low (j : GroupBelow r) := v ⟨j.val,hl j⟩
  obtain ⟨block,hb,hbe⟩ := hs r low (fun j => hv ⟨j.val,hl j⟩)
  let w (i : ↥s) : A i.val :=
    if h : r ≤ i.val then block ⟨i.val,hr.2 i.property h,h⟩
    else v ⟨i.val,mem_filter.mpr ⟨i.property,h⟩⟩
  refine ⟨w,?_,?_⟩
  · intro i
    unfold w
    split
    next h => exact hb ⟨i.val,hr.2 i.property h,h⟩
    next h => exact hv ⟨i.val,mem_filter.mpr ⟨i.property,h⟩⟩
  · intro full hfull
    have ht (j : ↥t) : full j.val = v j := by
      have he := hfull ⟨j.val,(mem_filter.mp j.property).1⟩
      simpa only [w,(mem_filter.mp j.property).2,dite_false] using he
    have hu (i : GroupRows r) : full i.val = block i := by
      have he := hfull ⟨i.val,hgroup i⟩
      simpa only [w,i.property.2,dite_true] using he
    have hw := hbe full (fun j => ht ⟨j.val,hl j⟩) hu
    intro i hi
    by_cases h : r ≤ i
    · exact hw ⟨i,hr.2 hi h,h⟩
    · exact hve full ht i (mem_filter.mpr ⟨hi,h⟩)

omit [Fintype T] [DecidableEq T] in
theorem group_partial (hs : GroupStep A good eqn) (s : Finset T)
    (hc : ∀ i ∈ s, ∀ j, j ≤ i → j ∈ s) :
    GroupPartial A good eqn s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      exact ⟨fun j => False.elim (notMem_empty _ j.property),
        fun j => False.elim (notMem_empty _ j.property),fun _ _ i hi => False.elim (notMem_empty i hi)⟩
    obtain ⟨r,hr⟩ := exists_maximal h
    refine group_extend A good eqn hs s hc r hr (ih _ ?_ ?_)
    · apply (ssubset_iff_of_subset (filter_subset _ _)).mpr
      exact ⟨r,hr.1,by simp⟩
    · intro i hi j hj
      obtain ⟨his,hir⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hc i his j hj,fun h' => hir (h'.trans hj)⟩

omit [DecidableEq T] in
theorem group_recursion (hs : GroupStep A good eqn) :
    ∃ full : ∀ i, A i, (∀ i, good i (full i)) ∧ ∀ i, eqn i full := by
  obtain ⟨v,hv,he⟩ := group_partial A good eqn hs univ (fun _ _ _ _ => mem_univ _)
  exact ⟨fun i => v ⟨i,mem_univ _⟩, fun i => hv ⟨i,mem_univ _⟩, fun i => he (fun j => v ⟨j,mem_univ _⟩) (fun _ => rfl) i (mem_univ _)⟩

end NoncommutingTargetRates
