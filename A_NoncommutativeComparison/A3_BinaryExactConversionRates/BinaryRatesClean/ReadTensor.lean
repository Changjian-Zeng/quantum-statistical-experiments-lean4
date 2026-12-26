import PacketRead

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker

variable {L : Type} {w : L → ℝ}

def Packet.tensor (X : Packet L) (n : ℕ) : Packet L where
  D := Fin n → X.D
  val := fun i => tensorPowerMat (X.val i) n
  hp := fun i => tensorPowerMat_posDef (X.hp i) n

theorem read_tensor {f : Packet L → ℝ} (hw : OpenPowers w) (r : Reading w f)
    (X : Packet L) (n : ℕ) : f (X.tensor n) = f X ^ n := by
  induction n with
  | zero =>
    let e := Equiv.ofUnique (Fin 0 → X.D) Unit
    have b : Equivalent w (X.tensor 0) (Packet.one L) := by
      apply equiv_move hw e
      intro i
      change (1 : Sq Unit).submatrix e e = tensorPowerMat (X.val i) 0
      rw [submatrix_one_equiv,tensor_zero]
    rw [r.equal b,r.one,pow_zero]
  | succ n ih =>
    have b : Equivalent w (X.tensor (n+1)) (X.prod (X.tensor n)) :=
      equiv_move hw (splitFirst X.D n) (fun i => (split_tensor (X.val i) n).symm)
    rw [r.equal b,r.mul,ih,pow_succ']

end JointGrid
#print axioms JointGrid.Packet.tensor
#print axioms JointGrid.read_tensor