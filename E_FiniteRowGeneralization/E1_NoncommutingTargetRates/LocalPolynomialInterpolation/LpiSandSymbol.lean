import LpiAct

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

omit [DecidableEq D] in
theorem sand_symbol (L R : Sq D) (A : Sq (Fin n → D)) :
    Sand L R (Symbolic A) = Symbolic (Tens n L * A * Tens n R) := by
  have aux (i j : Fin n → D) :
      (∏ k, ∑ a, ∑ b, C (σ := D × D) (L a (i k)) * C (R (j k) b) * X (R := ℂ) (a,b)) =
        ∑ x, ∑ y, C (Tens n L x i * Tens n R j y) * ∏ k, X (x k,y k) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [prod_mul_distrib,← map_mul,prod_mul_distrib,← map_prod,tens_apply]
  simp only [map_sum,map_mul,aeval_X,aeval_C,algebraMap_eq,map_prod,aux,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [swap_pairs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring


end LocalPolynomialInterpolation
