import QuantumCommon.WavePacket
import QuantumCommon.PrefixProject

/-! Domination of a constant-amplitude packet without orthogonality of its columns. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {G I : Type} [Fintype I]
    (U : Matrix G I ℂ) (W : Matrix G G ℂ) {a : ℝ}

private theorem flat_projection_le (I : Type) [Fintype I] [DecidableEq I] :
    vecProj (waveFlat I) ≤ 1 := by
  cases isEmpty_or_nonempty I with
  | inl h => exact le_of_eq (Subsingleton.elim _ _)
  | inr h =>
    have hs : ∑ i, ‖waveFlat I i‖ ^ 2 = 1 := by
      rw [← waveNorm_sq, wave_flat_unit, one_pow]
    have hp := (loewnerLE_iff_le _ _).mp
      (psd_le_trace_re_smul_one (vecProj_posSemidef (waveFlat I)))
    rw [vecProj_trace, ← Complex.ofReal_sum, Complex.ofReal_re, hs, Complex.ofReal_one,
      one_smul] at hp
    exact hp

theorem wave_packet_bound (hs : U * Uᴴ ≤ (a : ℂ) • W) :
    vecMulVec (wavePacket U) (star (wavePacket U)) ≤ (a : ℂ) • W := by
  classical
  have h := (Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr (flat_projection_le I))).mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, vecProj,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec] at h
  exact (sub_nonneg.mp h.nonneg).trans hs

theorem wave_packet_spectral [DecidableEq I] (p : I → ℝ) (ha : 0 ≤ a)
    (hp : ∀ j, 1 ≤ a * p j)
    (hu : U * diagonal (fun j => (p j : ℂ)) * Uᴴ ≤ W) :
    vecMulVec (wavePacket U) (star (wavePacket U)) ≤ (a : ℂ) • W := by
  let D := diagonal (fun j => (p j : ℂ))
  have hd : ((a : ℂ) • D - 1).PosSemidef := by
    unfold D
    rw [← diagonal_smul, ← diagonal_one, diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro j
    rw [Pi.smul_apply, smul_eq_mul, sub_nonneg]
    exact_mod_cast hp j
  have h := hd.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at h
  refine wave_packet_bound U W ((sub_nonneg.mp h.nonneg).trans ?_)
  rw [← sub_nonneg, ← smul_sub]
  exact ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu)).smul
    (show (0:ℂ) ≤ (a:ℂ) by exact_mod_cast ha)).nonneg

end QuantumCommon
