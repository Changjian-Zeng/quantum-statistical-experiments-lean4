import SectionInput
import SectionTop

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory JointGrid CongruentForms PeakForms
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000

variable {L : Type} {N M : ∀ W : Packet (Pairs L), Sq W.D}

theorem side_read_unitary (n : Compatible N) (f : Pairs L → Option L)
    (X Y : Packet L) (U : Matrix Y.D X.D ℂ) (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (link : ∀ i, U * X.val i = Y.val i * U) :
    U * (show Sq X.D from N (sidePacket f X)) =
      (show Sq Y.D from N (sidePacket f Y)) * U := by
  apply n.unitary (sidePacket f X) (sidePacket f Y) U hu hv
  intro i
  change U * extended X (f i) = extended Y (f i) * U
  cases f i with
  | none => rw [extended,extended,Matrix.mul_one,Matrix.one_mul]
  | some j => exact link j

theorem side_read_add (n : Compatible N) (f : Pairs L → Option L) (X Y : Packet L) :
    N (sidePacket f (X.sum Y)) = blk (N (sidePacket f X)) (N (sidePacket f Y)) := by
  let U : Sq (X.D ⊕ Y.D) := 1
  have iso : Uᴴ * U = 1 := by rw [show U = 1 from rfl,Matrix.conjTranspose_one,Matrix.one_mul]
  have co : U * Uᴴ = 1 := by rw [show U = 1 from rfl,Matrix.conjTranspose_one,Matrix.one_mul]
  have e := n.unitary (sidePacket f (X.sum Y)) ((sidePacket f X).sum (sidePacket f Y))
    U iso co (by
      intro i
      change (1 : Sq (X.D ⊕ Y.D)) * (show Sq (X.D ⊕ Y.D) from extended (X.sum Y) (f i)) =
        fromBlocks (extended X (f i)) 0 0 (extended Y (f i)) * (1 : Sq (X.D ⊕ Y.D))
      rw [Matrix.one_mul,Matrix.mul_one]
      cases f i with
      | none => exact Matrix.fromBlocks_one.symm
      | some j => rfl)
  rw [n.add] at e
  change (1 : Sq (X.D ⊕ Y.D)) * (show Sq (X.D ⊕ Y.D) from N (sidePacket f (X.sum Y))) =
    (show Sq (X.D ⊕ Y.D) from blk (N (sidePacket f X)) (N (sidePacket f Y))) * (1 : Sq (X.D ⊕ Y.D)) at e
  rw [Matrix.one_mul,Matrix.mul_one] at e
  exact e

theorem side_read_tensor (n : Compatible N) (f : Pairs L → Option L)
    (X : Packet L) (k : ℕ) :
    N (sidePacket f (X.tensor k)) = tensorPowerMat (N (sidePacket f X)) k := by
  let U : Sq (Fin k → X.D) := 1
  have iso : Uᴴ * U = 1 := by rw [show U = 1 from rfl,Matrix.conjTranspose_one,Matrix.one_mul]
  have co : U * Uᴴ = 1 := by rw [show U = 1 from rfl,Matrix.conjTranspose_one,Matrix.one_mul]
  have e := n.unitary (sidePacket f (X.tensor k)) ((sidePacket f X).tensor k)
    U iso co (by
      intro i
      change (1 : Sq (Fin k → X.D)) * (show Sq (Fin k → X.D) from extended (X.tensor k) (f i)) =
        tensorPowerMat (extended X (f i)) k * (1 : Sq (Fin k → X.D))
      rw [Matrix.one_mul,Matrix.mul_one]
      cases f i with
      | none =>
        rw [extended,extended,tensorPowerMat_one]
        rfl
      | some j => rfl)
  rw [n.tensor] at e
  change (1 : Sq (Fin k → X.D)) * (show Sq (Fin k → X.D) from N (sidePacket f (X.tensor k))) =
    (show Sq (Fin k → X.D) from tensorPowerMat (N (sidePacket f X)) k) * (1 : Sq (Fin k → X.D)) at e
  rw [Matrix.one_mul,Matrix.mul_one] at e
  exact e

theorem section_sqrt_tensor {D : Type} [Fintype D] [DecidableEq D]
    {A : Sq D} (ha : A.PosDef) (k : ℕ) :
    CFC.sqrt (tensorPowerMat A k) = tensorPowerMat (CFC.sqrt A) k := by
  have p := tensorPowerMat_posDef (form_sqrt_pos ha) k
  have e : tensorPowerMat (CFC.sqrt A) k ^ 2 = tensorPowerMat A k := by
    rw [sq,tensorPowerMat_mul,CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg]
  rw [← e,CFC.sqrt_sq _ p.posSemidef.nonneg]

end TargetForms
#print axioms TargetForms.side_read_unitary
#print axioms TargetForms.side_read_add
#print axioms TargetForms.side_read_tensor
#print axioms TargetForms.section_sqrt_tensor