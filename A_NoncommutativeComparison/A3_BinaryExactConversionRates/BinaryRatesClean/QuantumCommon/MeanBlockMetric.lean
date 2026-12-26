import QuantumCommon.MeanMetric
import QuantumCommon.MeanFramePower
import QuantumCommon.SignedTest

/-! The real symmetric pairing is positive definite on the Hermitian
subspace and bounded on every order interval below the reference. -/
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1500000

variable {I : Type} [Fintype I] [DecidableEq I] {R X : Sq I}

theorem mean_pair_comm (R X Y : Sq I) : meanPair R X Y = meanPair R Y X := by
  unfold meanPair
  rw [Matrix.mul_assoc _ _ Y,trace_mul_comm,← Matrix.mul_assoc]

theorem mean_pair_polar (R X Y : Sq I) :
    meanPair R (X-Y) (X-Y) = meanPair R X X + meanPair R Y Y - 2*meanPair R X Y := by
  have e := mean_pair_comm R X Y
  unfold meanPair at e ⊢
  simp only [Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re]
  linarith

theorem mean_pair_square (hr : R.PosDef) (hx : X.IsHermitian) :
    let A := mpow R (-1/4)
    meanPair R X X = ((A*X*A)ᴴ * (A*X*A)).trace.re := by
  intro A
  have ha : Aᴴ=A := (mpow_posDef hr _).1.eq
  have e : mpow R (-1/2) = A*A := by
    rw [show (-1/2:ℝ) = -1/4 + -1/4 by norm_num,mpow_add hr]
  rw [meanPair,e,conjTranspose_mul,conjTranspose_mul,ha,hx.eq]
  simp only [← Matrix.mul_assoc]
  conv_rhs => rw [trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem mean_pair_pos (hr : R.PosDef) (hx : X.IsHermitian) : 0 ≤ meanPair R X X := by
  rw [mean_pair_square hr hx]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

theorem mean_pair_zero (hr : R.PosDef) (hx : X.IsHermitian) (h : meanPair R X X = 0) :
    X = 0 := by
  let A := mpow R (-1/4)
  have ha : IsUnit A := (mpow_posDef hr _).isUnit
  have z : ((A*X*A)ᴴ * (A*X*A)).trace = 0 :=
    Complex.ext ((mean_pair_square hr hx).symm.trans h)
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).2.symm
  have e := trace_conjTranspose_mul_self_eq_zero_iff.mp z
  apply ha.mul_right_cancel
  apply ha.mul_left_cancel
  simpa only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc] using e

theorem mean_pair_reference (hr : R.PosDef) (X : Sq I) :
    meanPair R R X = X.trace.re := by
  have e : mpow R (-1/2) * R * mpow R (-1/2) = 1 := by
    calc
      _ = mpow R (-1/2 + 1 + -1/2) := by rw [mpow_add hr,mpow_add hr,mpow_one hr]
      _ = 1 := by norm_num; exact frame_mpow_zero hr
  rw [meanPair,e,Matrix.one_mul]

theorem mean_pair_trace_bound (hr : R.PosDef) (hx : X.PosSemidef) (hd : (R-X).PosSemidef) :
    meanPair R X X ≤ X.trace.re := by
  have hz := hx.mul_mul_conjTranspose_same (mpow R (-1/2))
  rw [(mpow_posDef hr _).1.eq] at hz
  have h := (Complex.nonneg_iff.mp (positive_trace_product hz hd).1).1
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re,sub_nonneg] at h
  change meanPair R X X ≤ meanPair R X R at h
  rwa [mean_pair_comm R X R,mean_pair_reference hr] at h

theorem mean_pair_bound (hr : R.PosDef) (hx : X.PosSemidef) (hd : (R-X).PosSemidef) :
    meanPair R X X ≤ R.trace.re := by
  have e := (Complex.nonneg_iff.mp hd.trace_nonneg).1
  rw [trace_sub,Complex.sub_re,sub_nonneg] at e
  exact (mean_pair_trace_bound hr hx hd).trans e

end QuantumCommon