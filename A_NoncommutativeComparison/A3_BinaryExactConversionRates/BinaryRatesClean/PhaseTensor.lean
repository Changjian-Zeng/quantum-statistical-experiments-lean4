import PhaseReindex
import PhaseFlat

noncomputable section
namespace CircleRead
open Matrix QCert JointGrid QuantumCommon BlockDiagMemory
open scoped Kronecker

theorem read_tensor_of_prod {L : Type} [Fintype L] (k : PhaseLabel L)
    (mul : ∀ X Y : Packet L, readOp k (X.prod Y) = readOp k X ⊗ₖ readOp k Y)
    (X : Packet L) (n : ℕ) : readOp k (X.tensor n) = tensorPowerMat (readOp k X) n := by
  induction n with
  | zero =>
    exact tensor_base k X (read_one k (X.tensor 0) (fun i => tensor_zero (X.val i)))
  | succ n ih =>
    refine (read_reindex k (X.tensor (n+1)) (X.prod (X.tensor n))
      (splitFirst X.D n) (fun i => split_tensor (X.val i) n)).trans ?_
    rw [mul, ih]
    exact (split_tensor (readOp k X) n).symm

end CircleRead

#print axioms CircleRead.read_tensor_of_prod
