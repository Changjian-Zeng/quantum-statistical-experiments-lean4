import OuterComparison.OuterOrder
import QuantumCommon.MeanBlockDomain

/-! Exterior projection of a tensor power of an anchor.
The complement is the tensor power of the original support projection. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {A P W : Sq I}

noncomputable def outerPower (P : Sq I) (n : ℕ) : Sq (Fin n → I) :=
  1 - tensorPowerMat (1 - P) n

theorem outer_power_projection (ha : IsQuantumState A) (hp : OuterProjection A P) (n : ℕ) :
    OuterProjection (tensorPowerMat A n) (outerPower P n) := by
  obtain ⟨h,e,z,d⟩ := hp
  have f := outer_complement_psd h e
  have g : (1 - P) * (1 - P) = 1 - P := by
    simpa only [f.1.eq] using outer_complement h e
  have k : (1 - P) * A = A := by
    rw [Matrix.sub_mul,Matrix.one_mul,outer_cut_perp ha.1 h z,sub_zero]
  unfold outerPower
  refine ⟨?_,?_,?_,?_⟩
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_one,(tensorPowerMat_isHermitian f.1 n).eq]
  · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      tensorPowerMat_mul, g, sub_self, sub_zero]
  · rw [Matrix.sub_mul, Matrix.one_mul, tensorPowerMat_mul, k, sub_self, Matrix.zero_mul]
  · rw [sub_sub_cancel]
    exact mean_domain_power f ha.1 d n

theorem outer_power_mass (ha : IsQuantumState A) (hp : OuterProjection A P)
    (hx : IsQuantumState W) (n : ℕ) :
    (outerPower P n * tensorPowerMat W n * outerPower P n).trace.re =
      1 - (1 - (P * W * P).trace.re) ^ n := by
  have u := outer_power_projection ha hp n
  have t := outer_residual u.1 u.2.1 (tensorPowerMat W n)
  rw [outerPower, sub_sub_cancel, tensorPowerMat_conjTranspose, tensorPowerMat_mul,
    tensorPowerMat_mul, tensorPowerMat_trace, outer_residual hp.1 hp.2.1, hx.2,
    (tensorPowerMat_isQuantumState hx n).2, ← outer_real_trace (outer_mass_bounds hx hp.1 hp.2.1).1,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow] at t
  have v := congrArg Complex.re t
  rw [Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re] at v
  unfold outerPower
  linarith only [v]

end QuantumCommon
