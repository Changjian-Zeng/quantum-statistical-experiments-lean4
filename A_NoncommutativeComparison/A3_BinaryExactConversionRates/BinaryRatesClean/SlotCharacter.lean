import MarkedCycle

noncomputable section
namespace TraceStates
open JointGrid SingleSign CongruentForms QCert Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {X Y Z : Packet L} {g : Packet L → ℝ} {v : L → ℝ}

open Equiv

structure Character where
  val : ∀ {α : Type} [Fintype α] [DecidableEq α], Perm α → ℂ
  move : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {π : Perm α} {σ : Perm β}, (∀ i, e (π i) = σ (e i)) → val π = val σ
  split : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (π : Perm α) (σ : Perm β), val (Perm.sumCongr π σ) = val π * val σ
  unit : ∀ (α : Type) [Fintype α] [DecidableEq α], val (1 : Perm α) = 1

def moment (χ : Character) (k : ℕ) : ℂ :=
  χ.val (pathSwap (List.finRange (k-1)))

def altValue (χ : Character) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * ∑ π : Perm (Fin n), parity π * χ.val π

def joinedValue (χ : Character) {β : Type} [Fintype β] [DecidableEq β] (l : List β)
    (α : Type) [Fintype α] [DecidableEq α] : ℂ :=
  ((Fintype.card α).factorial : ℂ)⁻¹ *
    ∑ π : Perm (Option α), parity π * χ.val (joined l π)

end TraceStates
#print axioms TraceStates.Character
#print axioms TraceStates.moment
#print axioms TraceStates.altValue
#print axioms TraceStates.joinedValue
