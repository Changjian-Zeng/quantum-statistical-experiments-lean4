import MarkedCycle

noncomputable section
namespace TraceStates
open Equiv SingleSign
set_option maxHeartbeats 1600000

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem mark_separate (l : List β) (σ : Perm α) :
    ∃ e : (Option β ⊕ α) ≃ (β ⊕ Option α), ∀ i,
      e ((Perm.sumCongr (pathSwap l) σ) i) = joined l (Equiv.optionCongr σ) (e i) := by
  let e : (Option β ⊕ α) ≃ (β ⊕ Option α) :=
    { toFun := fun
        | .inl none => .inr none
        | .inl (some b) => .inl b
        | .inr a => .inr (some a)
      invFun := fun
        | .inr none => .inl none
        | .inl b => .inl (some b)
        | .inr (some a) => .inr a
      left_inv := by rintro ((_ | b) | a) <;> rfl
      right_inv := by rintro (b | (_ | a)) <;> rfl }
  refine ⟨e, ?_⟩
  rintro (i | a)
  · have fixed : Perm.sumCongr 1 (Equiv.optionCongr σ) (e (.inl i)) = e (.inl i) := by
      cases i <;> rfl
    change e (.inl (pathSwap l i)) =
      loopAt α l (Perm.sumCongr 1 (Equiv.optionCongr σ) (e (.inl i)))
    rw [fixed]
    induction l with
    | nil => rfl
    | cons b l ih =>
      have step (j : Option β) : e (.inl (Equiv.swap none (some b) j)) =
          Equiv.swap (.inr none) (.inl b) (e (.inl j)) := by
        cases j with
        | none => simp [e]
        | some c =>
          by_cases h : c = b
          · subst c
            simp [e]
          · simp [e, Equiv.swap_apply_def, h]
      change e (.inl (Equiv.swap none (some b) (pathSwap l i))) =
        Equiv.swap (.inr none) (.inl b) (loopAt α l (e (.inl i)))
      rw [step, ih]
  · change Sum.inr (some (σ a)) = loopAt α l (.inr (some (σ a)))
    induction l with
    | nil => rfl
    | cons b l ih =>
      change Sum.inr (some (σ a)) =
        Equiv.swap (.inr none) (.inl b) (loopAt α l (.inr (some (σ a))))
      rw [← ih]
      simp [Equiv.swap_apply_def]

theorem mark_empty (σ : Perm (Option α)) :
    ∃ e : Option α ≃ (Empty ⊕ Option α), ∀ i, e (σ i) = joined ([] : List Empty) σ (e i) :=
  ⟨(Equiv.emptySum Empty (Option α)).symm, fun _ => rfl⟩

end TraceStates
#print axioms TraceStates.mark_separate
#print axioms TraceStates.mark_empty
