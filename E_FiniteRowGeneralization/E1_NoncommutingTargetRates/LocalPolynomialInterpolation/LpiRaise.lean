import LpiGrid

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial

theorem raise_bound {n b l : ℕ} (hn : n ≤ (b+1)*l) (hl : 1 ≤ l) {A M : ℝ}
    (hA : 1 ≤ A) (hM : 1 ≤ M) :
    A^n * (A^(n+l+1) * (A^n * M^l)) ≤ (A^(3*b+5)*M)^l := by
  rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add,mul_pow,← pow_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA ?_)
    (pow_nonneg (zero_le_one.trans hM) _)
  rw [Nat.add_mul,one_mul] at hn
  rw [Nat.add_mul,Nat.mul_assoc]
  omega


end LocalPolynomialInterpolation
