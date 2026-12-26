import QuantumCommon.FcPowerCost
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory Real
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 1600000
variable {I G U V : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {R : Fin 2 → Sq U}
    {W : Fin 2 → Sq V} {m n k i h u P M : ℕ}

theorem jdRelabel (e : I ≃ G) (he : ∀ j, Z j = (Y j).submatrix e e) :
    Exact Z Y := by
  have h : Exact (fun j => (Y j).submatrix e e) Y :=
    (common_relabel_iff e (Equiv.refl G) Y Y).mp (exact_id Y)
  rwa [funext he]

theorem jdSwap : Exact (fun j => Z j ⊗ₖ Y j) (fun j => Y j ⊗ₖ Z j) := by
  apply jdRelabel (Equiv.prodComm _ _)
  intro j
  ext x y
  exact mul_comm _ _

theorem jdAssoc : Exact (fun j => (Z j ⊗ₖ Y j) ⊗ₖ R j)
    (fun j => Z j ⊗ₖ (Y j ⊗ₖ R j)) := by
  apply jdRelabel (Equiv.prodAssoc _ _ _)
  intro j
  ext x y
  exact mul_assoc _ _ _

theorem jdSplit (Z : Fin 2 → Sq I) (m n : ℕ) :
    Exact (fcBlock Z (m+n)) (fun j => fcBlock Z m j ⊗ₖ fcBlock Z n j) :=
  jdRelabel (splitWord I m n) (fun j => tensor_split (Z j) m n)

theorem jdJoin (Z : Fin 2 → Sq I) (m n : ℕ) :
    Exact (fun j => fcBlock Z m j ⊗ₖ fcBlock Z n j) (fcBlock Z (m+n)) := by
  apply jdRelabel (splitWord I m n).symm
  intro j
  unfold fcBlock
  rw [tensor_split]
  ext x y
  simp

theorem jdOne (Z : Fin 2 → Sq I) :
    Exact (fcBlock Z 1) Z ∧ Exact Z (fcBlock Z 1) := by
  constructor
  · apply jdRelabel (Equiv.funUnique (Fin 1) I)
    intro j
    ext x y
    simp [fcBlock,tensorPowerMat_apply]
  · apply jdRelabel (Equiv.funUnique (Fin 1) I).symm
    intro j
    ext x y
    simp [fcBlock,tensorPowerMat_apply]

theorem jdZero (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) :
    Exact Z (fun j => Z j ⊗ₖ fcBlock Y 0 j) := by
  apply jdRelabel (Equiv.prodUnique I (Fin 0 → G)).symm
  intro j
  ext x y
  simp [fcBlock,tensorPowerMat_apply]

end QuantumCommon
