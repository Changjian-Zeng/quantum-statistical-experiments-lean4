import MarkedSum

noncomputable section
namespace TraceStates
open Equiv SingleSign
set_option maxHeartbeats 2200000

theorem character_reduce (χ ψ : Character) {α : Type} [Fintype α] [DecidableEq α]
    (π : Perm α) (a : α)
    (h : χ.val (joined ([] : List Empty) ((optionSubtypeNe a).symm.permCongr π)) =
      ψ.val (joined ([] : List Empty) ((optionSubtypeNe a).symm.permCongr π))) :
    χ.val π = ψ.val π := by
  let e := (optionSubtypeNe a).symm
  have m : ∀ i, e (π i) = e.permCongr π (e i) := by intro i; simp
  obtain ⟨p,b⟩ := mark_empty (e.permCongr π)
  rw [χ.move e m, ψ.move e m, χ.move p b, ψ.move p b]
  exact h

theorem character_empty (χ ψ : Character) {α : Type} [Fintype α] [DecidableEq α]
    [IsEmpty α] (π : Perm α) : χ.val π = ψ.val π := by
  have e : π = 1 := Equiv.ext fun i => isEmptyElim i
  rw [e, χ.unit, ψ.unit]

theorem joined_unique (χ ψ : Character)
    (h : ∀ k : ℕ, moment χ (k+1) = moment ψ (k+1)) (n : ℕ)
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hn : Fintype.card α = n) (l : List β) (hl : l.Nodup) (π : Perm (Option α)) :
    χ.val (joined l π) = ψ.val (joined l π) := by
  induction n using Nat.strongRecOn generalizing α β with
  | ind n ih =>
    have lt (a : α) : Fintype.card {i : α // i ≠ a} < n := by
      have r := rem_card a
      omega
    obtain ⟨⟨u,σ⟩,rfl⟩ := Perm.decomposeOption.symm.surjective π
    rw [Perm.decomposeOption_symm_apply]
    cases u with
    | none =>
      have fixed : χ.val σ = ψ.val σ := by
        cases isEmpty_or_nonempty α with
        | inl _ => exact character_empty χ ψ σ
        | inr ne =>
          obtain ⟨a⟩ := ne
          apply character_reduce χ ψ σ a
          exact ih _ (lt a) rfl [] List.nodup_nil _
      have e : swap none none = (1 : Perm (Option α)) := swap_self _
      obtain ⟨p,b⟩ := mark_separate l σ
      rw [e, one_mul, ← χ.move p b, ← ψ.move p b, χ.split, ψ.split,
        path_moment χ l hl, path_moment ψ l hl, h, fixed]
    | some a =>
      obtain ⟨p,b⟩ := mark_insert l a σ
      rw [← χ.move p b, ← ψ.move p b]
      exact ih _ (lt a) rfl (extendMark l) (extend_nodup l hl) _

theorem character_unique (χ ψ : Character)
    (h : ∀ k : ℕ, moment χ (k+1) = moment ψ (k+1))
    {α : Type} [Fintype α] [DecidableEq α] (π : Perm α) : χ.val π = ψ.val π := by
  cases isEmpty_or_nonempty α with
  | inl _ => exact character_empty χ ψ π
  | inr ne =>
    obtain ⟨a⟩ := ne
    apply character_reduce χ ψ π a
    exact joined_unique χ ψ h _ rfl [] List.nodup_nil _

end TraceStates

#print axioms TraceStates.character_reduce
#print axioms TraceStates.character_empty
#print axioms TraceStates.joined_unique
#print axioms TraceStates.character_unique
