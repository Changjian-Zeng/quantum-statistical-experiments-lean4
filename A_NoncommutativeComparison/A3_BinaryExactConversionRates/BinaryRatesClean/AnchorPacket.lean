import OrderColumnLift

noncomputable section
namespace ArcOrder
open BlockDiagMemory Matrix JointGrid CongruentForms QuantumCommon WordFixed QCert
open scoped MatrixOrder ComplexOrder

variable {L I : Type} [Fintype I] [DecidableEq I] {Z : Fin 2 → Sq I}

def anchorInput (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) (s : L → ℝ) :
    Packet (Option L) where
  D := u.F
  val
    | none => u.form 0 (-1)
    | some l => CFC.sqrt (u.form 0 (-1)) * u.form 1 (s l) * CFC.sqrt (u.form 0 (-1))
  hp := by
    intro i
    cases i with
    | none => exact chart_definite u hz 0 (-1)
    | some l =>
      have t := chart_definite u hz 1 (s l)
      have p := form_sandwich_pos (chart_definite u hz 0 (-1)) t.inv
      rw [plus_inv_inv t] at p
      exact p

def anchorWeight (s : L → ℝ) : Option L → ℝ
  | none => 1
  | some l => 1 - s l

end ArcOrder
#print axioms ArcOrder.anchorInput
#print axioms ArcOrder.anchorWeight
