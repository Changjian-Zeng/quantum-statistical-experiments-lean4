import QuantumCommon.MeanBlockMetric
import Tensor

/-! Multiplicativity of the reference pairing, for both conventions
for tensor powers. The normalization inequality is strict off the
reference state, including when the tested state is singular. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {R X : Sq I} {S Y : Sq J}

theorem mean_pair_trace_real (hr : R.PosDef) (hx : X.PosSemidef) :
    (mpow R (-1/2) * X * mpow R (-1/2) * X).trace = (meanPair R X X : ℂ) := by
  have h := hx.mul_mul_conjTranspose_same (mpow R (-1/2))
  rw [(mpow_posDef hr _).1.eq] at h
  exact Complex.ext rfl (Complex.nonneg_iff.mp (positive_trace_product h hx).1).2.symm

theorem mean_pair_kron (hr : R.PosDef) (hs : S.PosDef) (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    meanPair (R ⊗ₖ S) (X ⊗ₖ Y) (X ⊗ₖ Y) = meanPair R X X * meanPair S Y Y := by
  apply Complex.ofReal_injective
  rw [← mean_pair_trace_real (hr.kronecker hs) (hx.kronecker hy),mpow_tensor hr hs,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,trace_kronecker,
    mean_pair_trace_real hr hx,mean_pair_trace_real hs hy,Complex.ofReal_mul]

theorem mean_pair_tpow (hr : R.PosDef) (hx : X.PosSemidef) (n : ℕ) :
    meanPair (tpow R n) (tpow X n) (tpow X n) = meanPair R X X ^ n := by
  induction n with
  | zero =>
    change meanPair (1 : Sq Unit) 1 1 = _
    rw [mean_pair_reference PosDef.one,pow_zero]
    simp [trace_one]
  | succ n ih =>
    change meanPair (R ⊗ₖ tpow R n) (X ⊗ₖ tpow X n) (X ⊗ₖ tpow X n) = _
    rw [mean_pair_kron hr (tpow_pd hr n) hx (tpow_psd hx n),ih,pow_succ']

theorem mean_pair_inv_square (hr : R.PosDef) :
    mpow R (-1/2) ^ 2 * R = 1 := by
  calc
    _ = mpow R (-1/2 + -1/2 + 1) := by rw [sq,mpow_add hr,mpow_add hr,mpow_one hr]
    _ = 1 := by norm_num; exact frame_mpow_zero hr

theorem mean_pair_tensorPowerMat_inv (hr : R.PosDef) (n : ℕ) :
    mpow (tensorPowerMat R n) (-1/2) = tensorPowerMat (mpow R (-1/2)) n := by
  have hp := tensorPowerMat_posDef hr n
  have e : mpow (tensorPowerMat R n) (-1/2) ^ 2 = tensorPowerMat (mpow R (-1/2)) n ^ 2 := by
    apply hp.isUnit.mul_right_cancel
    rw [mean_pair_inv_square hp,sq,tensorPowerMat_mul,tensorPowerMat_mul,← sq,
      mean_pair_inv_square hr,tensorPowerMat_one]
  have h := congrArg CFC.sqrt e
  rwa [CFC.sqrt_sq _ (mpow_posDef hp _).posSemidef.nonneg,
    CFC.sqrt_sq _ (tensorPowerMat_posDef (mpow_posDef hr _) n).posSemidef.nonneg] at h

theorem mean_pair_tensorPowerMat (hr : R.PosDef) (hx : X.PosSemidef) (n : ℕ) :
    meanPair (tensorPowerMat R n) (tensorPowerMat X n) (tensorPowerMat X n) =
      meanPair R X X ^ n := by
  apply Complex.ofReal_injective
  rw [← mean_pair_trace_real (tensorPowerMat_posDef hr n) (tensorPowerMat_posSemidef hx n),
    mean_pair_tensorPowerMat_inv hr,tensorPowerMat_mul,tensorPowerMat_mul,tensorPowerMat_mul,
    tensorPowerMat_trace,mean_pair_trace_real hr hx,Complex.ofReal_pow]

theorem mean_pair_center (hr : R.PosDef) (htr : R.trace=1) (hx : IsQuantumState X) :
    meanPair R (X-R) (X-R) = meanPair R X X - 1 := by
  rw [mean_pair_polar,mean_pair_comm R X R,mean_pair_reference hr,mean_pair_reference hr,
    htr,hx.2,Complex.one_re]
  ring

theorem mean_pair_state (hr : R.PosDef) (htr : R.trace=1) (hx : IsQuantumState X) :
    1 ≤ meanPair R X X := by
  rw [← sub_nonneg,← mean_pair_center hr htr hx]
  exact mean_pair_pos hr (hx.1.1.sub hr.1)

theorem mean_pair_state_eq (hr : R.PosDef) (htr : R.trace=1) (hx : IsQuantumState X) :
    meanPair R X X = 1 ↔ X = R := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply mean_pair_zero hr (hx.1.1.sub hr.1)
    rw [mean_pair_center hr htr hx,h,sub_self]
  · intro h
    rw [h,mean_pair_reference hr,htr,Complex.one_re]

end QuantumCommon