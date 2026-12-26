import QuantumCommon.BinTensor
import QuantumCommon.BinSlopeVariance

noncomputable section
open Matrix Finset
open scoped ComplexOrder
namespace QuantumCommon

open QCert
open scoped Kronecker
set_option maxHeartbeats 1200000

variable {I U : Type} [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
theorem binLift_mul (N : ℕ) (L : Sq U) (J : Matrix U I ℂ) :
    binLift N (L * J) = (L ⊗ₖ (1 : Sq (Fin (N+1)))) * binLift N J := by
  ext ⟨u,k⟩ i
  simp [binLift, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]

theorem binTest_basis (N : ℕ) {L : Sq U} (hl : L * Lᴴ = 1) (hl' : Lᴴ * L = 1)
    (J : Matrix U I ℂ) (A : Sq U) (t : ℝ) :
    binTest N (L * A * Lᴴ) (L * J) t = binTest N A J t := by
  let D := L ⊗ₖ (1 : Sq (Fin (N+1)))
  have e : Dᴴ * D = 1 := by
    unfold D
    rw [conjTranspose_kronecker, ← mul_kronecker_mul,
      hl', conjTranspose_one, Matrix.one_mul, one_kronecker_one]
  have e' : D * Dᴴ = 1 := by
    unfold D
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hl, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]
  have h : binProduct N (L * A * Lᴴ) + t • 1 =
      D * (binProduct N A + t • 1) * Dᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, e']
    unfold D binProduct
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [binTest, binLift_mul, h, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv e, Matrix.inv_eq_right_inv e']
  change (D * binLift N J)ᴴ * (D * (_ * Dᴴ)) * (D * binLift N J) = _
  have hd {α : Type} (X : Matrix (U × Fin (N+1)) α ℂ) : Dᴴ * (D * X) = X := by
    rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  simp only [binTest, conjTranspose_mul, Matrix.mul_assoc, hd]

theorem binTest_spectrum (N : ℕ) {A : Sq U} (ha : A.IsHermitian) (J : Matrix U I ℂ) (t : ℝ) :
    binTest N A J t = binTest N (realDiag ha.eigenvalues)
      ((ha.eigenvectorUnitary : Sq U)ᴴ * J) t := by
  let L : Sq U := ha.eigenvectorUnitary
  have e : L * Lᴴ = 1 := Unitary.coe_mul_star_self ha.eigenvectorUnitary
  have f : Lᴴ * L = 1 := Unitary.coe_star_mul_self ha.eigenvectorUnitary
  have h := binTest_basis N e f (Lᴴ * J) (realDiag ha.eigenvalues) t
  rw [← Matrix.mul_assoc L Lᴴ, e, Matrix.one_mul] at h
  exact (congrArg (fun B => binTest N B J t) (spec_eq ha)).trans h

end QuantumCommon
