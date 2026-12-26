import InnerSpan
import ColumnLift
import DiagonalPower

noncomputable section
namespace ExteriorPowers
open TraceStates BlockDiagMemory JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Equiv
variable [Fintype L] {r : Ordinary v g} {x : X.D → ℝ}

theorem matched_flat (m : Matches r X x)
    {A : Sq (words (words X α) β).D} (a : flatten X α β A ∈ SlotSpan X (β × α)) :
    evaluate r (words (words X α) β) A =
      ((show Sq (words (words X α) β).D from wpow β (diagPower X (fun i => (x i : ℂ)) α)) * A).trace := by
  let B : Sq (words (words X α) β).D := wpow β (diagPower X (fun i => (x i : ℂ)) α)
  have e : flatten X α β B = diagPower X (fun i => (x i : ℂ)) (β × α) :=
    flatten_diag X _ α β
  rw [← flat_evaluate r X A,m _ _ a,← e,← flat_mul,flat_trace]

theorem turn_trace {D : Type} [Fintype D] (P H R : Sq D) :
    (H * (R * P)).trace = (P * H * R).trace := by
  rw [← Matrix.mul_assoc,Matrix.trace_mul_cycle]

theorem block_read (m : Matches r X x)
    {T : Matrix (words X α).D Y.D ℂ} {P : Sq (words X α).D}
    (t : Links (words X α) Y T) (i : Tᴴ*T=1) (p : T*Tᴴ=P) (s : P ∈ SlotSpan X α)
    (σ : Perm β) :
    evaluate r (words Y β) (slotRep Y β σ) =
      (wpow β (P * diagPower X (fun j => (x j : ℂ)) α) *
      (show Sq (β → (words X α).D) from slotRep (words X α) β σ)).trace := by
  let A : Sq (words (words X α) β).D := wpow β P
  let S := slotRep (words X α) β σ
  have h : flatten X α β (S*A) ∈ SlotSpan X (β × α) := by
    rw [flat_mul]
    apply slot_mul _ (inner_span s β)
    unfold S
    rw [outer_slot]
    exact Submodule.subset_span (Set.mem_range_self _)
  rw [lift_evaluate r t i p σ,matched_flat m h,turn_trace,wpow_mul]
  rfl

end ExteriorPowers
#print axioms ExteriorPowers.matched_flat
#print axioms ExteriorPowers.turn_trace
#print axioms ExteriorPowers.block_read
