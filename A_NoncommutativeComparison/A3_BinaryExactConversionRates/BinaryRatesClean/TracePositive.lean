import HermitianFunctional

noncomputable section
namespace ArcOrder
open Matrix QCert
open scoped MatrixOrder ComplexOrder Kronecker

theorem mul_trace_nn {I : Type} [Fintype I] {A B : Sq I}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  classical
  have h := (hb.mul_mul_conjTranspose_same (CFC.sqrt A)).trace_nonneg
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq, Matrix.trace_mul_cycle,
    CFC.sqrt_mul_sqrt_self A ha.nonneg] at h
  exact (Complex.nonneg_iff.mp h).1

theorem mul_trace_mono {I : Type} [Fintype I] {A B C : Sq I}
    (ha : A.PosSemidef) (h : B ≤ C) : (A * B).trace.re ≤ (A * C).trace.re := by
  have p := mul_trace_nn ha (Matrix.le_iff.mp h)
  rwa [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at p

theorem kronecker_hermitian {I O : Type} {A : Sq I} {B : Sq O}
    (ha : A.IsHermitian) (hb : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, ha.eq, hb.eq]

end ArcOrder
#print axioms ArcOrder.mul_trace_nn
#print axioms ArcOrder.mul_trace_mono
#print axioms ArcOrder.kronecker_hermitian
