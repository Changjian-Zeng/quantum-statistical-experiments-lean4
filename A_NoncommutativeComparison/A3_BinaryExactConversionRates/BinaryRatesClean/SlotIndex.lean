import BlockSupply

noncomputable section
namespace JointGrid
open Matrix QuantumCommon QCert BlockDiagMemory
open scoped Kronecker
set_option maxHeartbeats 1500000

variable {I J K D I' J' : Type}

def splitFirst (D : Type) (n : ℕ) : (Fin (n+1) → D) ≃ (D × (Fin n → D)) :=
  stepWord D n

theorem split_tensor (X : Sq D) (n : ℕ) :
    tensorPowerMat X (n+1) =
      (X ⊗ₖ tensorPowerMat X n).submatrix (splitFirst D n) (splitFirst D n) :=
  step_tensor X n

theorem tensor_zero [DecidableEq D] (X : Sq D) : tensorPowerMat X 0 = 1 := by
  ext x y : 1
  simp [tensorPowerMat_apply,Matrix.one_apply,Subsingleton.elim x y]

theorem kron_congr (e : I' ≃ I) (f : J' ≃ J) (X : Sq I) (Y : Sq J) :
    (X ⊗ₖ Y).submatrix (Equiv.prodCongr e f) (Equiv.prodCongr e f) =
      X.submatrix e e ⊗ₖ Y.submatrix f f := by
  rfl

theorem kron_assoc (X : Sq I) (Y : Sq J) (Z : Sq K) :
    (X ⊗ₖ (Y ⊗ₖ Z)).submatrix (Equiv.prodAssoc I J K) (Equiv.prodAssoc I J K) =
      (X ⊗ₖ Y) ⊗ₖ Z := by
  ext x y : 1
  exact (mul_assoc _ _ _).symm

theorem kron_comm (X : Sq I) (Y : Sq J) :
    (X ⊗ₖ Y).submatrix (Equiv.prodComm J I) (Equiv.prodComm J I) = Y ⊗ₖ X := by
  ext x y : 1
  exact mul_comm _ _

def peel (D J : Type) (n : ℕ) : ((Fin (n+1) → D) × J) ≃ D × ((Fin n → D) × J) :=
  (Equiv.prodCongr (splitFirst D n) (Equiv.refl J)).trans (Equiv.prodAssoc _ _ _)

def rotate (D J : Type) (n : ℕ) : ((Fin (n+1) → D) × J) ≃ (Fin n → D) × (D × J) :=
  (Equiv.prodCongr ((splitFirst D n).trans (Equiv.prodComm _ _)) (Equiv.refl J)).trans
    (Equiv.prodAssoc _ _ _)

theorem peel_tensor (X : Sq D) (Z : Sq J) (n : ℕ) :
    tensorPowerMat X (n+1) ⊗ₖ Z =
      (X ⊗ₖ (tensorPowerMat X n ⊗ₖ Z)).submatrix (peel D J n) (peel D J n) := by
  rw [split_tensor]
  ext x y : 1
  exact mul_assoc _ _ _

theorem rotate_tensor (X : Sq D) (Z : Sq J) (n : ℕ) :
    tensorPowerMat X (n+1) ⊗ₖ Z =
      (tensorPowerMat X n ⊗ₖ (X ⊗ₖ Z)).submatrix (rotate D J n) (rotate D J n) := by
  rw [split_tensor]
  ext x y : 1
  exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)

def permute [DecidableEq I] (e : I' ≃ I) : Matrix I' I ℂ := (1 : Sq I).submatrix e id

theorem permute_mul [DecidableEq I] [Fintype I] (e : I' ≃ I) (X : Matrix I J ℂ) :
    permute e * X = X.submatrix e id := by
  ext i j : 1
  simp [permute,Matrix.mul_apply,Matrix.one_apply,ite_mul]

theorem mul_permute_star [DecidableEq J] [Fintype J] (e : J' ≃ J) (X : Matrix I J ℂ) :
    X * (permute e)ᴴ = X.submatrix id e := by
  simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_submatrix] using
    congrArg Matrix.conjTranspose (permute_mul e Xᴴ)

theorem permute_sandwich [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I' ≃ I) (f : J' ≃ J) (X : Matrix I J ℂ) :
    permute e * X * (permute f)ᴴ = X.submatrix e f := by
  rw [permute_mul,mul_permute_star]
  rfl

theorem permute_star [DecidableEq I] [DecidableEq I'] (e : I' ≃ I) :
    (permute e)ᴴ = permute e.symm := by
  ext i j : 1
  have h : e.symm i = j ↔ e j = i := by rw [Equiv.symm_apply_eq,eq_comm]
  simp [permute,Matrix.one_apply,h]

theorem permute_coiso [Fintype I] [DecidableEq I] [DecidableEq I'] (e : I' ≃ I) :
    permute e * (permute e)ᴴ = 1 := by
  simpa only [Matrix.mul_one,submatrix_one_equiv] using permute_sandwich e e (1 : Sq I)

theorem permute_iso [Fintype I'] [DecidableEq I] [DecidableEq I'] (e : I' ≃ I) :
    (permute e)ᴴ * permute e = 1 := by
  simpa only [permute_star,Equiv.symm_symm] using permute_coiso e.symm

theorem relabel_permute [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    (e : I' ≃ I) (f : J' ≃ J) (Φ : CPTPMap I J) (A : Sq I) :
    (relabel e f Φ).apply (permute e * A * (permute e)ᴴ) =
      permute f * Φ.apply A * (permute f)ᴴ := by
  rw [permute_sandwich,permute_sandwich,relabel_apply]

theorem permute_apply [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    (e : I' ≃ I) (A : Sq I) :
    (relabel (Equiv.refl I) e (CPTPMap.id I)).apply A = permute e * A * (permute e)ᴴ := by
  rw [permute_sandwich]
  have h := relabel_apply (Equiv.refl I) e (CPTPMap.id I) A
  rw [CPTPMap.id_apply] at h
  exact h

end JointGrid
#print axioms JointGrid.splitFirst
#print axioms JointGrid.split_tensor
#print axioms JointGrid.tensor_zero
#print axioms JointGrid.kron_congr
#print axioms JointGrid.kron_assoc
#print axioms JointGrid.kron_comm
#print axioms JointGrid.peel
#print axioms JointGrid.rotate
#print axioms JointGrid.peel_tensor
#print axioms JointGrid.rotate_tensor
#print axioms JointGrid.permute
#print axioms JointGrid.permute_mul
#print axioms JointGrid.mul_permute_star
#print axioms JointGrid.permute_sandwich
#print axioms JointGrid.permute_star
#print axioms JointGrid.permute_coiso
#print axioms JointGrid.permute_iso
#print axioms JointGrid.relabel_permute
#print axioms JointGrid.permute_apply