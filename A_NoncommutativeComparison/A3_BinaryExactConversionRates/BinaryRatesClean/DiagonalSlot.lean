import ProductCharacter
import SlotAction

noncomputable section
namespace TraceStates
open JointGrid Matrix QCert BlockDiagMemory
set_option maxHeartbeats 1600000

variable {L : Type}

def diagPower (X : Packet L) (p : X.D → ℂ) (α : Type) [Fintype α] [DecidableEq α] :
    Sq (words X α).D :=
  diagonal (fun x : α → X.D => ∏ i, p (x i))

theorem diag_fixed (X : Packet L) (p : X.D → ℂ) {α : Type} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : (diagPower X p α * slotRep X α π).trace = fixedSum p π := by
  change (diagonal (fun x : α → X.D => ∏ i, p (x i)) * permute (slotPerm X π)).trace = _
  rw [trace, fixedSum]
  apply Finset.sum_congr rfl
  intro x _
  rw [diag_apply, diagonal_mul]
  have entry : permute (slotPerm X π) x x = (1 : Sq (α → X.D)) (x ∘ π) x := rfl
  rw [entry, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  split <;> simp_all

theorem diag_tensor (X : Packet L) (p : X.D → ℂ) (n : ℕ) :
    diagPower X p (Fin n) = tensorPowerMat (diagonal p) n := by
  change diagonal (fun x : Fin n → X.D => ∏ i, p (x i)) = tensorPowerMat (diagonal p) n
  ext x y : 1
  rw [tensorPowerMat_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [diagonal_apply_ne _ h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne p hi)).symm

end TraceStates
#print axioms TraceStates.diagPower
#print axioms TraceStates.diag_fixed
#print axioms TraceStates.diag_tensor
