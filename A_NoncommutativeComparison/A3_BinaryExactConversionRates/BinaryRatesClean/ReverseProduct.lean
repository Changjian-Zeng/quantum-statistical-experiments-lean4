import PureGrid

noncomputable section
namespace CircleLimits
open Matrix QCert
open scoped ComplexOrder MatrixOrder Kronecker

variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    {A : Sq D} {B : Sq E}

omit [Fintype D] [DecidableEq D] in
theorem reverse_positive (h : A.PosDef) (p : B.PosDef) :
    ((A.map star) ⊗ₖ (B⁻¹ ⊗ₖ (1 : Sq E))).PosDef := by
  change ((Aᴴ)ᵀ ⊗ₖ (B⁻¹ ⊗ₖ (1 : Sq E))).PosDef
  rw [h.1.eq]
  exact h.transpose.kronecker (p.inv.kronecker Matrix.PosDef.one)

theorem reverse_product (h : A.PosDef) (p : B.PosDef) :
    ((A.map star) ⊗ₖ (B⁻¹ ⊗ₖ (1 : Sq E)))⁻¹ =
      ((A⁻¹).map star) ⊗ₖ (B ⊗ₖ (1 : Sq E)) := by
  change ((Aᴴ)ᵀ ⊗ₖ (B⁻¹ ⊗ₖ (1 : Sq E)))⁻¹ =
    ((A⁻¹)ᴴ)ᵀ ⊗ₖ (B ⊗ₖ (1 : Sq E))
  rw [h.1.eq, h.inv.1.eq]
  apply Matrix.inv_eq_right_inv
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← transpose_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp p.isUnit),
    transpose_one, Matrix.mul_one, one_kronecker_one, one_kronecker_one]

end CircleLimits
#print axioms CircleLimits.reverse_positive
#print axioms CircleLimits.reverse_product
