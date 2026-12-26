import FactorOrder
import PositiveFactors
noncomputable section
namespace JointGrid
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

open scoped NNReal
variable {L : Type} {w : L → ℝ}

structure Packet (L : Type) where
  D : Type
  [fd : Fintype D]
  [dd : DecidableEq D]
  val : L → Sq D
  hp : ∀ i, (val i).PosDef

attribute [instance] Packet.fd Packet.dd

def Packet.sum (X Y : Packet L) : Packet L where
  D := X.D ⊕ Y.D
  val := fun i => Matrix.fromBlocks (X.val i) 0 0 (Y.val i)
  hp := fun i => positive_sum (X.hp i) (Y.hp i)

def Packet.prod (X Y : Packet L) : Packet L where
  D := X.D × Y.D
  val := fun i => X.val i ⊗ₖ Y.val i
  hp := fun i => positive_kron (X.hp i) (Y.hp i)

def Packet.one (L : Type) : Packet L where
  D := Unit
  val := fun _ => 1
  hp := fun _ => Matrix.PosDef.one

def Packet.zero (L : Type) : Packet L where
  D := Empty
  val := fun _ => 1
  hp := fun _ => Matrix.PosDef.one

def Equivalent (w : L → ℝ) (X Y : Packet L) :=
  Across w X.val Y.val ∧ Across w Y.val X.val

theorem equiv_move (hw : OpenPowers w) {X Y : Packet L} (e : X.D ≃ Y.D)
    (h : ∀ i, (Y.val i).submatrix e e = X.val i) : Equivalent w X Y := by
  have hu := fun i => (hw i).2.1
  have a := Across.refl w Y.val
  have r : (fun i => (Y.val i).submatrix e e) = X.val := funext h
  have b := a.move hu e (Equiv.refl Y.D)
  have c := a.move hu (Equiv.refl Y.D) e
  rw [r] at b c
  exact ⟨b,c⟩

def SumLaw (w : L → ℝ) : Prop :=
  ∀ {X Y Z T : Packet L}, Across w X.val Y.val → Across w Z.val T.val →
    Across w (X.sum Z).val (Y.sum T).val

def FlagLaw (w : L → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    Across w (fun i => Matrix.fromBlocks
      (exp (-w i * log a / 2) • (1:Sq Unit)) 0 0
      (exp (-w i * log b / 2) • (1:Sq Unit)))
      (fun i => exp (-w i * log (a+b) / 2) • (1:Sq Unit)) ∧
    Across w (fun i => exp (-w i * log (a+b) / 2) • (1:Sq Unit))
      (fun i => Matrix.fromBlocks
        (exp (-w i * log a / 2) • (1:Sq Unit)) 0 0
        (exp (-w i * log b / 2) • (1:Sq Unit)))

end JointGrid
#print axioms JointGrid.Packet
#print axioms JointGrid.Packet.sum
#print axioms JointGrid.Packet.prod
#print axioms JointGrid.Packet.one
#print axioms JointGrid.Packet.zero
#print axioms JointGrid.Equivalent
#print axioms JointGrid.equiv_move
#print axioms JointGrid.SumLaw
#print axioms JointGrid.FlagLaw
