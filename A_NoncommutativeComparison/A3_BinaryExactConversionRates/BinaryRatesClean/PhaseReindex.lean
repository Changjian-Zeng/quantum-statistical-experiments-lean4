import ReadUnitary

noncomputable section
namespace CircleRead
open Matrix QCert QuantumCommon JointGrid BlockDiagMemory

variable {L : Type} [Fintype L]

theorem read_reindex (k : PhaseLabel L) (X Y : Packet L) (e : X.D ≃ Y.D)
    (h : ∀ l, X.val l = (Y.val l).submatrix e e) :
    readOp k X = (readOp k Y).submatrix e e := by
  have t : ∀ i, permute e * Y.val i = X.val i * permute e := by
    intro i
    rw [h i, ← permute_sandwich, Matrix.mul_assoc (permute e * Y.val i),
      permute_iso, Matrix.mul_one]
  have u := read_unitary k Y X (permute e) (permute_iso e) (permute_coiso e) t
  rw [← permute_sandwich, u, Matrix.mul_assoc, permute_coiso, Matrix.mul_one]

omit [Fintype L] in
theorem tensor_base (k : PhaseLabel L) (X : Packet L)
    (h : readOp k (X.tensor 0) = 1) :
    readOp k (X.tensor 0) = tensorPowerMat (readOp k X) 0 :=
  h.trans (tensor_zero (readOp k X)).symm

end CircleRead

#print axioms CircleRead.read_reindex
#print axioms CircleRead.tensor_base
