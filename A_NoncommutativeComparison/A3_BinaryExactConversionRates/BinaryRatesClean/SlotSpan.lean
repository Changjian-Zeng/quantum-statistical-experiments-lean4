import SlotAction

noncomputable section
namespace TraceStates
open JointGrid QCert Matrix

variable {L α : Type} [Fintype α] [DecidableEq α] {X : Packet L}

def SlotSpan (X : Packet L) (α : Type) [Fintype α] [DecidableEq α] :
    Submodule ℂ (Sq (words X α).D) := Submodule.span ℂ (Set.range (slotRep X α))

theorem slot_span {A B : Sq (words X α).D}
    (h : ∀ π, (A * slotRep X α π).trace = (B * slotRep X α π).trace)
    {P : Sq (words X α).D} (p : P ∈ SlotSpan X α) :
    (A * P).trace = (B * P).trace := by
  unfold SlotSpan at p
  induction p using Submodule.span_induction with
  | mem T q =>
    obtain ⟨π,rfl⟩ := q
    exact h π
  | zero => rw [Matrix.mul_zero, Matrix.mul_zero]
  | add T U _ _ ht hu =>
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, ht, hu]
  | smul c T _ ht =>
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, ht]

theorem slot_commute {P : Sq (words X α).D} (p : P ∈ SlotSpan X α) :
    Links (words X α) (words X α) P := by
  unfold SlotSpan at p
  induction p using Submodule.span_induction with
  | mem T q =>
    obtain ⟨π,rfl⟩ := q
    exact slot_links X π
  | zero =>
    intro i
    rw [Matrix.zero_mul, Matrix.mul_zero]
  | add T U _ _ ht hu =>
    intro i
    rw [Matrix.add_mul, Matrix.mul_add, ht i, hu i]
  | smul c T _ ht =>
    intro i
    rw [Matrix.smul_mul, Matrix.mul_smul, ht i]

end TraceStates

#print axioms TraceStates.SlotSpan
#print axioms TraceStates.slot_span
#print axioms TraceStates.slot_commute
