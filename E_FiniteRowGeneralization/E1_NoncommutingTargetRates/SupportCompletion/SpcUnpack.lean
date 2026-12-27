import CentralTargetRates

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] {r : ℕ}

def bundle (K : Matrix (Fin r × D) I ℂ) : CPMap I D where
  krausLen := r
  kraus a := K.submatrix (Prod.mk a) id

theorem bundle_col (K : Matrix (Fin r × D) I ℂ) : KCol (bundle K) = K := rfl

theorem bundle_gram (K : Matrix (Fin r × D) I ℂ) : (bundle K).krausSum = Kᴴ * K :=
  (column_gram (bundle K)).symm

theorem bundle_undo (M : CPMap I D) : bundle (KCol M) = M := rfl

theorem bundle_act (K : Matrix (Fin r × D) I ℂ) (A : Sq D) (B : Sq I) :
    (bundle (((1:Sq (Fin r)) ⊗ₖ A) * K)).apply B =
      A * (bundle K).apply B * Aᴴ := by
  have e (a : Fin r) :
      (bundle (((1:Sq (Fin r)) ⊗ₖ A) * K)).kraus a = A * (bundle K).kraus a := by
    ext i j
    simp [bundle,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,ite_mul]
  simp only [CPMap.apply,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [e a,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem bundle_fix (K : Matrix (Fin r × D) I ℂ) (A : Sq D) (B : Sq I)
    (h : ((1:Sq (Fin r)) ⊗ₖ A) * K * B = K * B) :
    A * (bundle K).apply B = (bundle K).apply B := by
  have e (a : Fin r) : A * (bundle K).kraus a * B = (bundle K).kraus a * B := by
    ext i j
    have ht := congrArg (fun M : Matrix (Fin r × D) I ℂ => M (a,i) j) h
    simpa [bundle,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,ite_mul] using ht
  simp only [CPMap.apply,Matrix.mul_sum,← Matrix.mul_assoc]
  apply Finset.sum_congr rfl
  intro a _
  rw [e a]

end SupportCompletion
