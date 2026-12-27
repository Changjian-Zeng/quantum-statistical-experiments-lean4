import NxUp
import NcResetFloor

namespace NoncommutingTargetRates
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker
variable {m l : ℕ} {D U Q I A B O : Type} [Fintype D] [Fintype U] [Fintype Q] 
    [DecidableEq D] [DecidableEq U] [DecidableEq Q]
    [Fintype I] [Fintype A] [Fintype B] [Fintype O]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq O]

omit [Fintype A] [DecidableEq A] in
theorem lower_single (K : Matrix A I ℂ) (a b : I) (x y : A) :
    (K * single a b (1:ℂ) * Kᴴ) x y = K x a * star (K y b) := by
  simp [Matrix.mul_apply,single_apply,ite_and,mul_ite]

omit [Fintype O] [DecidableEq O] [DecidableEq B] in
theorem lower_post_entry (K : Matrix O B ℂ) (T : Sq A →ₗ[ℂ] Sq B) (a b : A) (x y : O) :
    (((1:Sq A) ⊗ₖ K) * choiOnPairs T * ((1:Sq A) ⊗ₖ K)ᴴ) (a,x) (b,y) =
      (K * T (single a b 1) * Kᴴ) x y := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,choiOnPairs,Matrix.one_apply,ite_mul,apply_ite]

theorem lower_pre_entry (K : Matrix A I ℂ) (T : Sq A →ₗ[ℂ] Sq B) (a b : I) (x y : B) :
    ((Kᵀ ⊗ₖ (1:Sq B)) * choiOnPairs T * (Kᵀ ⊗ₖ (1:Sq B))ᴴ) (a,x) (b,y) =
      T (K * single a b (1:ℂ) * Kᴴ) x y := by
  rw [← unit_expansion (K * single a b (1:ℂ) * Kᴴ),map_sum,Matrix.sum_apply,
    Fintype.sum_prod_type,sum_comm]
  simp only [map_smul,Matrix.smul_apply,smul_eq_mul,lower_single]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,choiOnPairs,Matrix.one_apply,ite_mul,apply_ite,
    Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

end NoncommutingTargetRates
