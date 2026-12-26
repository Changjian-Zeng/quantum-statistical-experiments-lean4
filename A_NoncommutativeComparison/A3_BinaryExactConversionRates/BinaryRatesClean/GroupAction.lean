import GroupDomain
import GroupSandwich
import SymPacket
import PiValue
noncomputable section
namespace CongruentForms
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1000000
open JointGrid SingleSign Filter Topology
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ} {f : Packet L → ℝ}
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ}
variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ}

theorem split_action (G : J → Sq D) (t : ↥(typeSet J n)) :
    (splitIso D t)ᴴ * piMat (fun j => symAct (G j) (t.val j)) * splitIso D t =
      (symColumn D n)ᴴ * mixedGram G (reprWord t) * symColumn D n := by
  have h : (blockCols D t)ᴴ * piMat (fun j => tensorPowerMat (G j) (t.val j))
      * blockCols D t = piMat (fun j => symAct (G j) (t.val j)) := group_pi G t
  rw [← h,Matrix.mul_assoc,Matrix.mul_assoc ((blockCols D t)ᴴ * _),split_range,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,split_range]
  exact group_raw G t

theorem split_const (A : Sq D) (t : ↥(typeSet J n)) :
    (splitIso D t)ᴴ * piMat (fun j => symAct A (t.val j)) * splitIso D t =
      symAct A n := (split_action (fun _ => A) t).trans (by rw [group_const];rfl)

theorem split_order {A : Sq D} (ha : A.PosDef) (t : ↥(typeSet J n)) :
    splitIso D t * symAct A n * (splitIso D t)ᴴ ≤ piMat (fun j => symAct A (t.val j)) := by
  refine compression_le (symAct_posDef ha n).posSemidef
    (piMat_pos fun j => (symAct_posDef ha (t.val j)).posSemidef)
    (split_iso D t) (split_const A t) ?_
  rw [piMat_mul,symAct_mul]
  simp only [symAct_mul]
  exact split_const _ _

end CongruentForms
#print axioms CongruentForms.split_action
#print axioms CongruentForms.split_const
#print axioms CongruentForms.split_order
