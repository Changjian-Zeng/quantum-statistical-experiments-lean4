import SplitConclusion
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

noncomputable section

namespace SphereMoments

open Matrix QCert
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D] [DecidableEq D]

def realAction (H : Sq D) : EuclideanSpace ℂ D →ₗ[ℝ] EuclideanSpace ℂ D :=
  H.toEuclideanLin.restrictScalars ℝ

theorem realAction_apply (H : Sq D) (z : EuclideanSpace ℂ D) :
    (realAction H z).ofLp = H *ᵥ z.ofLp := rfl

theorem real_det_normSq (H : Sq D) :
    LinearMap.det (realAction H) = Complex.normSq H.det := by
  rw [realAction, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  rfl

theorem real_det {H : Sq D} (h : H.PosDef) :
    LinearMap.det (realAction H) = H.det.re ^ 2 := by
  rw [real_det_normSq, Complex.normSq_apply, ← (Complex.pos_iff.mp h.det_pos).2]
  ring

end SphereMoments

#print axioms SphereMoments.realAction
#print axioms SphereMoments.realAction_apply
#print axioms SphereMoments.real_det_normSq
#print axioms SphereMoments.real_det
