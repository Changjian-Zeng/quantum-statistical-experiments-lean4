import GroupIndex
import SymAction
import CompressionOrder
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

omit [DecidableEq D] in
theorem transfer_sandwich {E I : Type} [Fintype E] (e : E ≃ D)
    (A : Sq D) (S : Matrix E I ℂ) :
    (S.submatrix e.symm id)ᴴ * A * S.submatrix e.symm id =
      Sᴴ * A.submatrix e e * S := by
  have a : (A.submatrix e e).submatrix e.symm e.symm = A := by
    ext i j : 1
    simp
  rw [conjTranspose_submatrix]
  conv_lhs => arg 1; arg 2; rw [← a]
  rw [Matrix.submatrix_mul_equiv _ _ _ e.symm,Matrix.submatrix_mul_equiv _ _ _ e.symm]
  rfl

theorem group_raw (G : J → Sq D) (t : ↥(typeSet J n)) :
    let S := (symColumn D n).submatrix (unpack D t).symm id
    Sᴴ * piMat (fun j => tensorPowerMat (G j) (t.val j)) * S =
      (symColumn D n)ᴴ * mixedGram G (reprWord t) * symColumn D n := by
  intro S
  rw [split_mixed G t]
  exact transfer_sandwich _ _ _

theorem group_pi (G : J → Sq D) (t : ↥(typeSet J n)) :
    let B := piMat (fun j => symColumn D (t.val j))
    Bᴴ * piMat (fun j => tensorPowerMat (G j) (t.val j)) * B =
      piMat (fun j => symAct (G j) (t.val j)) := by
  intro B
  unfold B
  rw [piMat_star,piMat_mul,piMat_mul]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem group_const (A : Sq D) (t : ↥(typeSet J n)) :
    mixedGram (fun _ : J => A) (reprWord t) = tensorPowerMat A n := rfl

end CongruentForms
#print axioms CongruentForms.transfer_sandwich
#print axioms CongruentForms.group_raw
#print axioms CongruentForms.group_pi
#print axioms CongruentForms.group_const
