import ReadInverse

noncomputable section
namespace CircleRead
open Matrix QCert ExteriorPowers SphereCalculus
open scoped MatrixOrder ComplexOrder Kronecker

variable {D E : Type}

def pairVec (x : D → ℂ) (y : E → ℂ) : D × E → ℂ := fun i => x i.1 * y i.2

theorem pair_polynomial (P : D → Polynomial ℂ) (Q : E → Polynomial ℂ) (S : Polynomial ℂ) :
    ∃ R : D × E → Polynomial ℂ, ∀ z,
      vecAt R z = S.eval z • pairVec (vecAt P z) (vecAt Q z) := by
  refine ⟨fun i => S * (P i.1 * Q i.2), fun z => ?_⟩
  funext i
  simp only [vecAt, Polynomial.eval_mul, Pi.smul_apply, smul_eq_mul, pairVec]

theorem pair_basis [DecidableEq D] [DecidableEq E] (i : D) (j : E) :
    pairVec (Pi.single i 1) (Pi.single j 1) = Pi.single (i,j) 1 := by
  funext ⟨a,b⟩
  by_cases h : a = i <;> by_cases e : b = j <;> simp [pairVec, h, e]

variable [Fintype D] [Fintype E]

theorem pair_mulVec (A : Sq D) (B : Sq E) (x : D → ℂ) (y : E → ℂ) :
    (A ⊗ₖ B) *ᵥ pairVec x y = pairVec (A *ᵥ x) (B *ᵥ y) := by
  funext ⟨i,j⟩
  simp only [pairVec, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_inner (x : D → ℂ) (y : E → ℂ) (u : D → ℂ) (v : E → ℂ) :
    star (pairVec x y) ⬝ᵥ pairVec u v = (star x ⬝ᵥ u) * (star y ⬝ᵥ v) := by
  simp only [pairVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_mul_sum, Pi.star_apply,
    star_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem pair_form [DecidableEq D] [DecidableEq E] {A : Sq D} {B : Sq E}
    (a : A.PosDef) (b : B.PosDef) (x : D → ℂ) (y : E → ℂ) :
    inverseForm (A ⊗ₖ B) (pairVec x y) = inverseForm A x * inverseForm B y := by
  have p : (star x ⬝ᵥ A⁻¹ *ᵥ x).im = 0 := a.inv.1.im_star_dotProduct_mulVec_self x
  have q : (star y ⬝ᵥ B⁻¹ *ᵥ y).im = 0 := b.inv.1.im_star_dotProduct_mulVec_self y
  unfold inverseForm
  rw [Matrix.inv_kronecker, pair_mulVec, pair_inner, Complex.mul_re, p, q, zero_mul, sub_zero]

end CircleRead

#print axioms CircleRead.pairVec
#print axioms CircleRead.pair_polynomial
#print axioms CircleRead.pair_basis
#print axioms CircleRead.pair_mulVec
#print axioms CircleRead.pair_inner
#print axioms CircleRead.pair_form
