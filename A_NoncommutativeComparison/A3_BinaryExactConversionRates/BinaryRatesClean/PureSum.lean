import TraceList

noncomputable section
namespace TraceStates

theorem pure_sum {A B α : Type} [Fintype A] [Fintype B] [Fintype α]
    [DecidableEq α] [Nonempty α] (f : (α → A ⊕ B) → ℂ)
    (h : ∀ x, (∃ i j, (x i).isLeft ≠ (x j).isLeft) → f x = 0) :
    (∑ x, f x) = (∑ x : α → A, f (Sum.inl ∘ x)) + ∑ y : α → B, f (Sum.inr ∘ y) := by
  let e : ((α → A) ⊕ (α → B)) → (α → A ⊕ B) :=
    Sum.elim (fun x => Sum.inl ∘ x) (fun y => Sum.inr ∘ y)
  obtain ⟨i⟩ := ‹Nonempty α›
  have inj : Function.Injective e := by
    rintro (x | x) (y | y) eq
    · exact congrArg Sum.inl (funext fun j => Sum.inl.inj (congrFun eq j))
    · have bad : Sum.inl (x i) = Sum.inr (y i) := congrFun eq i
      cases bad
    · have bad : Sum.inr (x i) = Sum.inl (y i) := congrFun eq i
      cases bad
    · exact congrArg Sum.inr (funext fun j => Sum.inr.inj (congrFun eq j))
  have vanish (x : α → A ⊕ B) (hx : x ∉ Set.range e) : f x = 0 := by
    apply h
    by_contra! same
    apply hx
    cases hi : (x i).isLeft with
    | true =>
      have left (j : α) : (x j).isLeft = true := (same j i).trans hi
      exact ⟨.inl (fun j => (x j).getLeft (left j)), funext fun j => Sum.inl_getLeft _ _⟩
    | false =>
      have right (j : α) : (x j).isRight = true := by
        have b : (x j).isLeft = false := (same j i).trans hi
        simpa using b
      exact ⟨.inr (fun j => (x j).getRight (right j)), funext fun j => Sum.inr_getRight _ _⟩
  rw [← Fintype.sum_of_injective e inj (f ∘ e) f vanish (fun _ => rfl),
    Fintype.sum_sum_type]
  rfl

end TraceStates
#print axioms TraceStates.pure_sum
