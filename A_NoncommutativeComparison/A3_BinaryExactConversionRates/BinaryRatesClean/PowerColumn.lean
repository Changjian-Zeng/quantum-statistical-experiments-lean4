import TargetTest

noncomputable section
namespace TargetForms
open Matrix QCert QuantumCommon BlockDiagMemory CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1200000

def jointWords (D E : Type) (k : ℕ) : ((Fin k → D) × (Fin k → E)) ≃ (Fin k → D × E) where
  toFun z i := (z.1 i,z.2 i)
  invFun w := (Prod.fst ∘ w,Prod.snd ∘ w)
  left_inv _ := rfl
  right_inv _ := rfl

def jointColumn (D E : Type) [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (k : ℕ) : Matrix (Fin k → D × E) (↥(typeSet D k) × ↥(typeSet E k)) ℂ :=
  ((symColumn D k).map star ⊗ₖ symColumn E k).submatrix (jointWords D E k).symm id

variable {D E : Type}

theorem joint_tensor (A : Sq D) (B : Sq E) (k : ℕ) :
    (tensorPowerMat (A ⊗ₖ B) k).submatrix (jointWords D E k) (jointWords D E k) =
      tensorPowerMat A k ⊗ₖ tensorPowerMat B k := by
  ext x y : 1
  change (∏ i, A (x.1 i) (y.1 i) * B (x.2 i) (y.2 i)) =
    (∏ i, A (x.1 i) (y.1 i)) * (∏ i, B (x.2 i) (y.2 i))
  rw [Finset.prod_mul_distrib]

variable [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem joint_transpose (A : Sq D) (k : ℕ) :
    ((symColumn D k).map star)ᴴ * tensorPowerMat Aᵀ k * (symColumn D k).map star =
      (symAct A k)ᵀ := by
  have e : ((symColumn D k).map star)ᴴ = (symColumn D k)ᵀ := by
    ext i j : 1
    exact star_star _
  rw [e,symAct_tensor,transpose_mul,transpose_mul,← Matrix.mul_assoc]
  rfl

theorem joint_column (A : Sq D) (B : Sq E) (k : ℕ) :
    (jointColumn D E k)ᴴ * tensorPowerMat (Aᵀ ⊗ₖ B) k * jointColumn D E k =
      (symAct A k)ᵀ ⊗ₖ symAct B k := by
  rw [jointColumn,transfer_sandwich,joint_tensor,conjTranspose_kronecker,
    ← mul_kronecker_mul,← mul_kronecker_mul,joint_transpose,symAct_tensor B]

theorem joint_iso (D E : Type) [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (k : ℕ) : (jointColumn D E k)ᴴ * jointColumn D E k = 1 := by
  simpa only [transpose_one,one_kronecker_one,tensorPowerMat_one,Matrix.mul_one,
    symAct_one] using joint_column (1 : Sq D) (1 : Sq E) k

end TargetForms
#print axioms TargetForms.jointWords
#print axioms TargetForms.jointColumn
#print axioms TargetForms.joint_tensor
#print axioms TargetForms.joint_transpose
#print axioms TargetForms.joint_column
#print axioms TargetForms.joint_iso