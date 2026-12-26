import SlotCharacter
import MarkSeparate

noncomputable section
namespace TraceStates
open Equiv

theorem parity_congr {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (π : Perm α) : parity (e.permCongr π) = parity π := by
  rw [parity,parity,Perm.sign_permCongr]

theorem alt_card (χ : Character) (α : Type) [Fintype α] [DecidableEq α] :
    ((Fintype.card α).factorial : ℂ)⁻¹ * (∑ π : Perm α, parity π * χ.val π) =
      altValue χ (Fintype.card α) := by
  let e := Fintype.equivFin α
  rw [altValue]
  congr 1
  apply Fintype.sum_equiv e.permCongr
  intro π
  have h : χ.val π = χ.val (e.permCongr π) := χ.move e (fun i => by simp)
  rw [parity_congr,h]

theorem joined_start (χ : Character) (n : ℕ) :
    joinedValue χ ([] : List Empty) (Fin n) = ((n:ℂ)+1) * altValue χ (n+1) := by
  have a (π : Perm (Option (Fin n))) : χ.val (joined ([] : List Empty) π) = χ.val π := by
    obtain ⟨e,h⟩ := mark_empty π
    exact (χ.move e h).symm
  have h := alt_card χ (Option (Fin n))
  rw [Fintype.card_option,Fintype.card_fin] at h
  have pos : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [joinedValue,Fintype.card_fin,← h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ pos,one_mul]
  simp only [a]

end TraceStates

#print axioms TraceStates.parity_congr
#print axioms TraceStates.alt_card
#print axioms TraceStates.joined_start
