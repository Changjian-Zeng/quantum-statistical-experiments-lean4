import MarkedCycle

noncomputable section
namespace TraceStates
open Equiv
set_option maxHeartbeats 2200000

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def markEquiv (β : Type) (a : α) :
    (Option β ⊕ Option {i : α // i ≠ a}) ≃ (β ⊕ Option α) where
  toFun
    | .inl none => .inr none
    | .inl (some b) => .inl b
    | .inr i => .inr (some (optionSubtypeNe a i))
  invFun
    | .inl b => .inl (some b)
    | .inr none => .inl none
    | .inr (some i) => .inr ((optionSubtypeNe a).symm i)
  left_inv := by
    rintro ((_ | b) | i)
    · rfl
    · rfl
    · exact congrArg Sum.inr ((optionSubtypeNe a).symm_apply_apply i)
  right_inv := by
    rintro (b | (_ | i))
    · rfl
    · rfl
    · exact congrArg (fun x : α => Sum.inr (some x)) ((optionSubtypeNe a).apply_symm_apply i)

theorem move_swap (e : α ≃ β) (i j x : α) :
    e (swap i j x) = swap (e i) (e j) (e x) := by
  simp only [swap_apply_def, e.injective.eq_iff, apply_ite e]

theorem move_loop (a : α) (l : List β)
    (x : Option β ⊕ Option {i : α // i ≠ a}) :
    markEquiv β a (loopAt {i : α // i ≠ a} (extendMark l) x) =
      loopAt α l (swap (.inr none) (.inr (some a)) (markEquiv β a x)) := by
  let f := (markEquiv β a).trans (swap (.inr none) (.inr (some a)))
  have p : f (.inr none) = .inr none := by
    change swap (Sum.inr none : β ⊕ Option α) (.inr (some a)) (.inr (some (optionSubtypeNe a none))) = _
    rw [optionSubtypeNe_none, swap_apply_right]
  have q (b : β) : f (.inl (some b)) = .inl b := by
    change swap (Sum.inr none : β ⊕ Option α) (.inr (some a)) (.inl b) = _
    exact swap_apply_of_ne_of_ne (by simp) (by simp)
  have h (k : List β) : f (loopAt {i : α // i ≠ a} (k.map some) x) = loopAt α k (f x) := by
    induction k with
    | nil => simp [loopAt]
    | cons b k ih =>
      change f (swap (.inr none) (.inl (some b))
        (loopAt {i : α // i ≠ a} (k.map some) x)) =
        swap (.inr none) (.inl b) (loopAt α k (f x))
      rw [move_swap, p, q, ih]
  change markEquiv β a (swap (.inr none) (.inl none)
    (loopAt {i : α // i ≠ a} (l.map some) x)) = _
  rw [move_swap]
  have u : markEquiv β a (.inr none) = .inr (some a) := by
    change Sum.inr (some (optionSubtypeNe a none)) = _
    rw [optionSubtypeNe_none]
  rw [u, swap_comm]
  exact h l

theorem mark_insert (l : List β) (a : α) (σ : Perm α) :
    ∃ e : (Option β ⊕ Option {i : α // i ≠ a}) ≃ (β ⊕ Option α), ∀ i,
      e (joined (extendMark l) ((Equiv.optionSubtypeNe a).symm.permCongr σ) i) =
        joined l (Equiv.swap none (some a) * Equiv.optionCongr σ) (e i) := by
  refine ⟨markEquiv β a, ?_⟩
  intro i
  rw [joined, joined, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, move_loop]
  congr 1
  cases i with
  | inl k =>
    cases k with
    | none =>
      change swap (Sum.inr none : β ⊕ Option α) (.inr (some a)) (.inr none) =
        .inr (swap none (some a) none)
      rw [swap_apply_left, swap_apply_left]
    | some b =>
      change swap (Sum.inr none : β ⊕ Option α) (.inr (some a)) (.inl b) = .inl b
      exact swap_apply_of_ne_of_ne (by simp) (by simp)
  | inr j =>
    change swap (Sum.inr none : β ⊕ Option α) (.inr (some a))
        (.inr (some (optionSubtypeNe a ((optionSubtypeNe a).symm.permCongr σ j)))) =
      .inr (swap none (some a) (some (σ (optionSubtypeNe a j))))
    rw [permCongr_apply, apply_symm_apply, symm_symm]
    simp [swap_apply_def, apply_ite Sum.inr]

end TraceStates

#print axioms TraceStates.markEquiv
#print axioms TraceStates.move_swap
#print axioms TraceStates.move_loop
#print axioms TraceStates.mark_insert
