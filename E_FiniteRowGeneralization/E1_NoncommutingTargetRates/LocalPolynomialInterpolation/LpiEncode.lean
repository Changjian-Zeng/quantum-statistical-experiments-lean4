import LpiSymbol

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ

theorem letter_hom (A : Sq D) : (Letter A).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  simpa using (isHomogeneous_C (D × D) (A i j)).mul (isHomogeneous_X ℂ (i,j))

theorem letter_sub (A B : Sq D) : Letter (A-B) = Letter A - Letter B := by
  simp only [Matrix.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem letter_add (A B : Sq D) : Letter (A+B) = Letter A + Letter B := by
  simp only [Matrix.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem symbol_add (A B : Sq (Fin n → D)) :
    Symbolic (A+B) = Symbolic A + Symbolic B := by
  simp only [Matrix.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem symbol_smul (c : ℂ) (A : Sq (Fin n → D)) :
    Symbolic (c • A) = C c * Symbolic A := by
  simp only [Matrix.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]

theorem symbol_sum {T : Type} (s : Finset T) (A : T → Sq (Fin n → D)) :
    Symbolic (∑ i ∈ s, A i) = ∑ i ∈ s, Symbolic (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [sum_insert h,sum_insert h,symbol_add,ih]

theorem symbol_tensor (A : Fin n → Sq D) :
    Symbolic (SlotTensor A) = ∏ j, Letter (A j) := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.of_apply,prod_mul_distrib,map_prod]


end LocalPolynomialInterpolation
