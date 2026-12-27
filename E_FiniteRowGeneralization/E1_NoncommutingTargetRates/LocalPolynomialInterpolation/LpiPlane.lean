import LpiIdeal
import LpiSeries

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

def Below (P U : Sq D) : Prop := U * P = P ∧ P * U = P

omit [DecidableEq D] in
theorem Below.trans {P V U : Sq D} (a : Below P V) (b : Below V U) : Below P U := by
  constructor
  · conv_lhs => rhs; rw [← a.1]
    rw [← Matrix.mul_assoc,b.1,a.1]
  · conv_lhs => lhs; rw [← a.2]
    rw [Matrix.mul_assoc,b.2,a.2]

omit [DecidableEq D] in
theorem below_diff {H P U : Sq D} (a : Below H P) (b : Below P U) (hh : H*H=H) :
    Below (P-H) (U-H) := by
  unfold Below
  simp only [Matrix.sub_mul,Matrix.mul_sub,a.1,a.2,b.1,b.2,(a.trans b).1,(a.trans b).2,hh,sub_self, sub_zero,and_self]

omit [DecidableEq D] in
theorem diff_idem {H U : Sq D} (hh : H * H = H) (hu : U * U = U) (b : Below H U) :
    (U-H) * (U-H) = U-H := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hu,b.1,b.2,hh,sub_self,sub_zero]

theorem compatible_map {H P U : Sq D} (a : Below H P) (b : Below P U)
    (hp : P * P = P) (L : Sq D) {f : Pol} (h : f ∈ (DefectIdeal P)^n) :
    Sand L (U-H) f ∈ (DefectIdeal P)^n := by
  have e : (1-P)*(U-H)*P = 0 := by
    rw [Matrix.mul_assoc,Matrix.sub_mul U H P,b.1,a.2,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
      hp,a.1,sub_self]
  have z := Ideal.mem_map_of_mem (Sand L (U-H)) h
  rw [Ideal.map_pow] at z
  exact (pow_le_pow_left' (defect_map P L _ e) n) z

theorem compatible_left (P L : Sq D) (hp : P * P = P) {f : Pol} (h : f ∈ (DefectIdeal P)^n) :
    Sand L 1 f ∈ (DefectIdeal P)^n := by
  have e : (1-P)*(1:Sq D)*P = 0 := by
    rw [Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
  have z := Ideal.mem_map_of_mem (Sand L 1) h
  rw [Ideal.map_pow] at z
  exact (pow_le_pow_left' (defect_map P L _ e) n) z


end LocalPolynomialInterpolation
