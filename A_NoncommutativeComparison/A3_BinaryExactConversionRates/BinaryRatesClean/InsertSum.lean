import MarkInsert
import MeanCard

noncomputable section
namespace TraceStates
open Equiv

theorem insert_sum (χ : Character) {β : Type} [Fintype β] [DecidableEq β] (l : List β)
    {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    (∑ σ : Equiv.Perm α, parity σ *
      χ.val (joined l (Equiv.swap none (some a) * Equiv.optionCongr σ))) =
      ((Fintype.card {i : α // i ≠ a}).factorial : ℂ) *
        joinedValue χ (extendMark l) {i : α // i ≠ a} := by
  have nz : ((Fintype.card {i : α // i ≠ a}).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [joinedValue, ← mul_assoc, mul_inv_cancel₀ nz, one_mul]
  apply Fintype.sum_equiv (Equiv.optionSubtypeNe a).symm.permCongr
  intro σ
  obtain ⟨e,h⟩ := mark_insert l a σ
  rw [parity_congr, χ.move e h]

theorem rem_card {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {i : α // i ≠ a} + 1 = Fintype.card α := by
  rw [← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe a)

end TraceStates

#print axioms TraceStates.insert_sum
#print axioms TraceStates.rem_card
