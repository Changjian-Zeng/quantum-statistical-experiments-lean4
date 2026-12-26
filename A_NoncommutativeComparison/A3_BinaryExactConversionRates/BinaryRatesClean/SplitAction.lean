import CompleteStep

noncomputable section
namespace JointLift
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I D O F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype O] [DecidableEq O] [Fintype F] [DecidableEq F]

def liftCP (I : Type) [Fintype I] [DecidableEq I] (T : CPMap D O) :
    CPMap (I × D) (I × O) where
  krausLen := T.krausLen
  kraus := fun j => (1 : Sq I) ⊗ₖ T.kraus j

theorem liftCP_apply (T : CPMap D O) (X : Sq (I × D)) (i j : I) (a b : O) :
    (liftCP I T).apply X (i,a) (j,b) = T.apply (X.submatrix (Prod.mk i) (Prod.mk j)) a b := by
  simp only [liftCP,CPMap.apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [conjTranspose_kronecker,conjTranspose_one]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem liftCP_block (T : CPMap D O) (X : Sq (I × D)) (i j : I) :
    ((liftCP I T).apply X).submatrix (Prod.mk i) (Prod.mk j) =
      T.apply (X.submatrix (Prod.mk i) (Prod.mk j)) := by
  ext a b : 1
  exact liftCP_apply T X i j a b

variable (Φ : CPTPMap (D ⊕ F) (O ⊕ F))

def splitL : CPMap D O where
  krausLen := Φ.krausLen
  kraus := fun j => (Φ.kraus j).toBlocks₁₁

def splitR : CPMap D F where
  krausLen := Φ.krausLen
  kraus := fun j => (Φ.kraus j).toBlocks₂₁

def splitU : CPMap F O where
  krausLen := Φ.krausLen
  kraus := fun j => (Φ.kraus j).toBlocks₁₂

def splitV : CPMap F F where
  krausLen := Φ.krausLen
  kraus := fun j => (Φ.kraus j).toBlocks₂₂

end JointLift

#print axioms JointLift.liftCP
#print axioms JointLift.liftCP_apply
#print axioms JointLift.liftCP_block
#print axioms JointLift.splitL
#print axioms JointLift.splitR
#print axioms JointLift.splitU
#print axioms JointLift.splitV
