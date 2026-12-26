import QuantumCommon.BinChannelDilation

/-! The exact scale forces a surjective dilation when the comparison
    matrix must be strictly positive on the full output. -/
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1200000

variable {H D E : Type} [Fintype H] [Fintype D] [Fintype E]
  [DecidableEq H] [DecidableEq D] [DecidableEq E]
  {A : Sq H} {B : Sq D} {R : Sq (D × E)} {V : Matrix (D × E) H ℂ}

theorem binPadding_edge (hA : A.IsHermitian) (hV : Vᴴ * V = 1)
    (ht : (binChannel_drop D E).apply (V * A * Vᴴ) = B)
    (hr : R.PosDef) {d : ℝ} (he : R * V = (d:ℂ) • (V * A))
    (hm : ((d:ℂ) • B - (binChannel_drop D E).apply R).PosSemidef) :
    V * Vᴴ = 1 := by
  let P : Sq (D × E) := V * Vᴴ
  have hp : Pᴴ = P := by simp only [P, conjTranspose_mul, conjTranspose_conjTranspose]
  have hi : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  have he' : R * P = (d:ℂ) • (V * A * Vᴴ) := by
    unfold P
    rw [← Matrix.mul_assoc, he, Matrix.smul_mul]
  have hh : P * R = R * P := by
    have h := congrArg Matrix.conjTranspose he'
    rw [conjTranspose_mul, hp, hr.1.eq, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_mul, hA.eq, ← Matrix.mul_assoc V] at h
    exact h.trans he'.symm
  have hn : (R - R * P).PosSemidef := by
    have h := hr.posSemidef.mul_mul_conjTranspose_same (1-P)
    rw [conjTranspose_sub, conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
      hh, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc R P P, hi,
      sub_self, sub_zero] at h
    exact h
  have hz : R - R * P = 0 := by
    apply hn.trace_eq_zero_iff.mp
    apply le_antisymm _ hn.trace_nonneg
    have hl := hm.trace_nonneg
    rw [trace_sub, CPTPMap.apply_trace] at hl
    rw [trace_sub, ← (binChannel_drop D E).apply_trace (R * P), he',
      CPTPMap.apply_smul, ht]
    exact sub_nonpos.mpr (sub_nonneg.mp hl)
  have e := congrArg (fun X => R⁻¹ * X) (sub_eq_zero.mp hz)
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (R.isUnit_iff_isUnit_det.mp hr.isUnit),
    Matrix.one_mul] at e
  exact e.symm

end QuantumCommon
