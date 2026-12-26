import QuantumCommon.AtAngleSupport
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

open Real
variable {I α : Type} [Fintype I] [Fintype α] {M : Sq I} {v : α → ℝ} {E : α → Sq I}

/-- Use a whole positive eigenspace of M M* at once. -/
def atAngleSvd (M E : Sq I) (v : ℝ) : Sq I := ((sqrt v:ℂ)⁻¹) • (E * M)

theorem AtSpectrum.svd_pos (h : AtSpectrum M v E) (i : α) : 0 < (E i).trace.re := by
  have hp := atAngle_proj_pos (h.herm i) (h.idem i)
  obtain ⟨ha,hb⟩ := Complex.nonneg_iff.mp hp.trace_nonneg
  exact lt_of_le_of_ne ha (fun e => h.ne i
    (hp.trace_eq_zero_iff.mp (Complex.ext e.symm hb.symm)))

theorem AtSpectrum.svd_left (h : AtSpectrum (M*Mᴴ) v E) (i : α) :
    M * (atAngleSvd M (E i) (v i))ᴴ = (sqrt (v i):ℂ) • E i := by
  have hs : (sqrt (v i):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (h.pos i)).ne'
  have he : (sqrt (v i):ℂ)^2 = (v i:ℂ) := by exact_mod_cast Real.sq_sqrt (h.pos i).le
  have hu : (sqrt (v i):ℂ)⁻¹ * (v i:ℂ) = (sqrt (v i):ℂ) := by
    calc
      _ = (sqrt (v i):ℂ)⁻¹ * (sqrt (v i):ℂ)^2 := congrArg ((sqrt (v i):ℂ)⁻¹ * ·) he.symm
      _ = _ := by rw [sq, inv_mul_cancel_left₀ hs]
  rw [atAngleSvd, conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    conjTranspose_mul, (h.herm i).eq, Matrix.mul_smul, ← Matrix.mul_assoc, h.eig, smul_smul, hu]

theorem AtSpectrum.svd_range (h : AtSpectrum (M*Mᴴ) v E) (i : α) :
    atAngleSvd M (E i) (v i) * (atAngleSvd M (E i) (v i))ᴴ = E i := by
  have hs : (sqrt (v i):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr (h.pos i)).ne'
  conv_lhs => lhs; unfold atAngleSvd
  rw [Matrix.smul_mul, Matrix.mul_assoc, h.svd_left, Matrix.mul_smul, h.idem, inv_smul_smul₀ hs]

theorem AtSpectrum.svd_partial (h : AtSpectrum (M*Mᴴ) v E) (i : α) :
    atAngleSvd M (E i) (v i) * (atAngleSvd M (E i) (v i))ᴴ * atAngleSvd M (E i) (v i) =
      atAngleSvd M (E i) (v i) := by
  rw [h.svd_range, atAngleSvd, Matrix.mul_smul, ← Matrix.mul_assoc, h.idem]

theorem AtSpectrum.svd_trace (h : AtSpectrum (M*Mᴴ) v E) (i : α) :
    ((atAngleSvd M (E i) (v i))ᴴ * atAngleSvd M (E i) (v i)).trace = (E i).trace := by
  rw [trace_mul_comm,h.svd_range]

theorem AtSpectrum.svd_read (h : AtSpectrum (M*Mᴴ) v E) (i : α) :
    ((atAngleSvd M (E i) (v i))ᴴ * M).trace = (E i).trace * (sqrt (v i):ℂ) := by
  rw [trace_mul_comm,h.svd_left,trace_smul,smul_eq_mul,mul_comm]

theorem AtSpectrum.svd_expand (h : AtSpectrum (M*Mᴴ) v E) :
    M = ∑ i, (sqrt (v i):ℂ) • atAngleSvd M (E i) (v i) := by
  have he (i) : (sqrt (v i):ℂ) • atAngleSvd M (E i) (v i) = E i * M :=
    smul_inv_smul₀ (show (sqrt (v i):ℂ) ≠ 0 by exact_mod_cast (sqrt_pos.mpr (h.pos i)).ne') _
  simp only [he, ← Matrix.sum_mul]
  exact (atAngle_cancel h.support).symm

end QuantumCommon
