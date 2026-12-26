import QuantumCommon.SteadyMarginal

/-! Compatibility of the second marginal with arbitrary rectangular compression. -/
namespace QuantumCommon
open Matrix
open scoped Kronecker

theorem aux_compress {E β γ : Type} [Fintype E] [DecidableEq E] [Fintype β]
    (J : Matrix β γ ℂ) (X : Matrix (E × β) (E × β) ℂ) :
    auxMarginal (((1 : Matrix E E ℂ) ⊗ₖ J)ᴴ * X * ((1 : Matrix E E ℂ) ⊗ₖ J)) =
      Jᴴ * auxMarginal X * J := by
  have hm : auxMarginal X = ∑ t : E, X.submatrix (Prod.mk t) (Prod.mk t) := by
    ext i j
    simp [auxMarginal]
  rw [hm, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_kronecker, conjTranspose_one]
  have h (a b : E) (i : γ) (j : β) :
      (((1 : Matrix E E ℂ) ⊗ₖ Jᴴ) * X) (a,i) (b,j) =
        (Jᴴ * X.submatrix (Prod.mk a) (Prod.mk b)) i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [Matrix.one_apply, Matrix.mul_apply, ite_mul]
  ext i j
  simp only [auxMarginal, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Matrix.mul_apply]
  simp [h, Matrix.one_apply, ite_mul, mul_ite]

end QuantumCommon
