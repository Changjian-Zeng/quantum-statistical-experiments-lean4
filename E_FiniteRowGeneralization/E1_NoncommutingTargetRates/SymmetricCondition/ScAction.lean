import ScTensor
import ScExtend

namespace SymmetricCondition
open Finset MvPolynomial
variable {I : Type} [Fintype I]
local notation "Poly" => MvPolynomial (I × I) ℂ

scoped notation "LeftAct" => (fun {ι : Type} [Fintype ι] (P : Matrix ι ι ℂ) =>
  MvPolynomial.aeval (R := ℂ) (fun ij : ι × ι =>
    ∑ k, MvPolynomial.C (σ := ι × ι) (P (Prod.fst ij) k) * MvPolynomial.X (R := ℂ) (k, Prod.snd ij)))
scoped notation "Ray" => (fun {ι : Type} (A : Matrix ι ι ℂ) =>
  MvPolynomial.aeval (R := ℂ) (fun ij : ι × ι =>
    Polynomial.C (A (Prod.fst ij) (Prod.snd ij)) * Polynomial.X))
scoped notation "TestPoly" => (fun {ι : Type} [Fintype ι] {n : ℕ}
    (a : (Fin n → ι) → ℂ) (c : Fin n → ι) =>
  ∑ x, MvPolynomial.C (σ := ι × ι) (a x) * ∏ l, MvPolynomial.X (R := ℂ) (x l, c l))

theorem act_comp (P Q : Matrix I I ℂ) :
    (LeftAct Q).comp (LeftAct P) = LeftAct (P * Q) := by
  apply MvPolynomial.algHom_ext
  intro ij
  simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq,
    Matrix.mul_apply, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem act_idem {P : Matrix I I ℂ} (hp : P*P = P) (f : Poly) :
    LeftAct P (LeftAct P f) = LeftAct P f := by
  change (LeftAct P).comp (LeftAct P) f = _
  rw [act_comp,hp]

theorem act_ray (P A : Matrix I I ℂ) : (Ray A).comp (LeftAct P) = Ray (P * A) := by
  apply MvPolynomial.algHom_ext
  intro ij
  simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, aeval_C, Polynomial.algebraMap_apply,
    Matrix.mul_apply, sum_mul, mul_assoc]
  rfl

theorem act_test {n : ℕ} (P : Matrix I I ℂ) (a : (Fin n → I) → ℂ) (c : Fin n → I) :
    LeftAct P (TestPoly a c) = TestPoly (fun y => ∑ x, a x * Tens n P x y) c := by
  simp only [map_sum,map_mul,map_prod,aeval_C,algebraMap_eq,aeval_X,
    Fintype.prod_sum,prod_mul_distrib, mul_sum, sum_mul, mul_assoc, Matrix.of_apply]
  rw [sum_comm]

theorem ray_test {n : ℕ} (A : Matrix I I ℂ) (a : (Fin n → I) → ℂ) (c : Fin n → I) :
    (Ray A (TestPoly a c)).coeff n = ∑ x, a x * Tens n A x c := by
  simp only [map_sum,map_mul,map_prod,aeval_C,Polynomial.algebraMap_apply,
    aeval_X,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul,Matrix.of_apply]
  simp only [← map_prod,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  simp

end SymmetricCondition
