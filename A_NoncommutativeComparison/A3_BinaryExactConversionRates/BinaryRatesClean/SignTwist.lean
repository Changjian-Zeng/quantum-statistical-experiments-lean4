import SlotCharacter
import MeanCard

noncomputable section
namespace TraceStates
open Equiv SingleSign

theorem parity_path {α : Type} [Fintype α] [DecidableEq α] (l : List α) :
    parity (pathSwap l) = (-1:ℂ)^l.length := by
  induction l with
  | nil =>
    change parity (1 : Perm (Option α)) = (-1:ℂ)^0
    rw [parity_one, pow_zero]
  | cons i l ih =>
    have e : parity (swap none (some i)) = -1 := by
      simp [parity, Perm.sign_swap (show none ≠ some i by simp)]
    change parity (swap none (some i) * pathSwap l) = (-1:ℂ)^(l.length+1)
    rw [parity_mul, e, ih, pow_succ']

def twist (χ : Character) : Character where
  val π := parity π * χ.val π
  move := by
    intro α β _ _ _ _ e π σ h
    have eq : e.permCongr π = σ := by
      apply Equiv.ext
      intro x
      rw [permCongr_apply, h, apply_symm_apply]
    rw [χ.move e h, ← eq, parity_congr]
  split := by
    intro α β _ _ _ _ π σ
    have e : parity (Perm.sumCongr π σ) = parity π * parity σ := by
      simp only [parity, Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
    rw [e, χ.split]
    ring
  unit := by
    intro α _ _
    rw [parity_one, χ.unit, one_mul]

theorem twist_moment (χ : Character) (k : ℕ) :
    moment (twist χ) (k+1) = (-1:ℂ)^k * moment χ (k+1) := by
  change parity (pathSwap (List.finRange k)) * moment χ (k+1) = _
  rw [parity_path, List.length_finRange]

theorem twist_alt (χ : Character) (n : ℕ) :
    altValue (twist χ) n = (n.factorial : ℂ)⁻¹ * ∑ π : Perm (Fin n), χ.val π := by
  simp only [altValue, twist, ← mul_assoc, parity_sq, one_mul]

end TraceStates

#print axioms TraceStates.parity_path
#print axioms TraceStates.twist
#print axioms TraceStates.twist_moment
#print axioms TraceStates.twist_alt
