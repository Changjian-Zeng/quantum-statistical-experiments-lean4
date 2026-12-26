import AlternatingMean
import SlotAction

noncomputable section
namespace TraceStates
open JointGrid Matrix QCert
open scoped ComplexOrder MatrixOrder

variable {L α : Type} [Fintype α] [DecidableEq α]

theorem slot_diag_zero (X : Packet L) {x : α → X.D} (hx : Function.Injective x)
    {π : Equiv.Perm α} (ne : π ≠ 1) : slotRep X α π x x = 0 := by
  have h : slotPerm X π x ≠ x := by
    intro e
    apply ne
    ext i
    exact hx (congrFun e i)
  change (1:Sq (α → X.D)) (slotPerm X π x) x = 0
  rw [Matrix.one_apply,ite_eq_right h]

theorem alt_diag (X : Packet L) {x : α → X.D} (hx : Function.Injective x) :
    altMean (slotRep X α) x x = (Fintype.card (Equiv.Perm α) : ℂ)⁻¹ := by
  let z : (words X α).D := x
  change altMean (slotRep X α) z z = _
  rw [altMean,Matrix.smul_apply,Matrix.sum_apply,Finset.sum_eq_single (1:Equiv.Perm α)]
  · rw [parity_one,map_one,one_smul,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  · intro π _ ne
    rw [Matrix.smul_apply,show slotRep X α π z z = 0 from slot_diag_zero X hx ne,smul_zero]
  · simp

theorem alt_ne (X : Packet L) (α : Type) [Fintype α] [DecidableEq α]
    (h : Fintype.card α ≤ Fintype.card X.D) : altMean (slotRep X α) ≠ 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  intro he
  have a := alt_diag X e.injective
  rw [he] at a
  exact (inv_ne_zero (by positivity : (Fintype.card (Equiv.Perm α) : ℂ) ≠ 0)) a.symm

end TraceStates

#print axioms TraceStates.slot_diag_zero
#print axioms TraceStates.alt_diag
#print axioms TraceStates.alt_ne
