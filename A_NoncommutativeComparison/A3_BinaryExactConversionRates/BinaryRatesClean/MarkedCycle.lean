import AlternatingMean

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

open Equiv
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def loopAt (α : Type) [DecidableEq α] (l : List β) : Perm (β ⊕ Option α) :=
  (l.map (fun i => Equiv.swap (Sum.inr none) (Sum.inl i))).prod

def joined (l : List β) (π : Perm (Option α)) : Perm (β ⊕ Option α) :=
  loopAt α l * Equiv.Perm.sumCongr 1 π

def extendMark (l : List β) : List (Option β) := none :: l.map some

end TraceStates
#print axioms TraceStates.loopAt
#print axioms TraceStates.joined
#print axioms TraceStates.extendMark
