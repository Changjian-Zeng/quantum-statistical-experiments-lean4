import GramData
import GramDerivative

noncomputable section
namespace SphereMoments
open Matrix QCert CircleLimits
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] [DecidableEq D]

theorem gram_second {G A : ℝ → Sq D} {B : Sq D} {t : ℝ}
    (h : (G t).PosDef) (d : HasDerivAt G (A t) t) (e : HasDerivAt A B t) :
    HasDerivAt (fun s => invFirst (G s) (A s)) (invSecond (G t) (A t) B) t := by
  have q := gram_derivative h d
  refine ((q.neg.mul e).mul q).congr_deriv ?_
  simp only [invSecond, Pi.mul_apply, Pi.neg_apply, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem quad_deriv {H : ℝ → Sq D} {F : Sq D} {t : ℝ}
    (a : HasDerivAt H F t) (x : D → ℂ) :
    HasDerivAt (fun s => quad (H s) x) (quad F x) t := by
  let q : Sq D →ₗ[ℝ] ℝ :=
    { toFun := fun M => quad M x
      map_add' := by
        intro M N
        simp only [quad, add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := by
        intro c M
        change quad (c • M) x = c * quad M x
        rw [quad, smul_mulVec, dotProduct_smul, ← Complex.coe_smul, smul_eq_mul,
          Complex.re_ofReal_mul, quad] }
  exact q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t a

end SphereMoments

#print axioms SphereMoments.gram_second
#print axioms SphereMoments.quad_deriv
