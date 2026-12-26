import QuantumCommon.WaveBranch
import QuantumCommon.WaveSingle

/-! Normalized constant amplitudes and their images under isometries. -/
noncomputable section
namespace QuantumCommon
open Matrix

def waveFlat (I : Type) [Fintype I] : I → ℂ :=
  fun _ => (((Real.sqrt (Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ)

def wavePacket {G I : Type} [Fintype I] (U : Matrix G I ℂ) : G → ℂ :=
  U *ᵥ waveFlat I

theorem wave_flat_unit (I : Type) [Fintype I] [Nonempty I] :
    waveNorm (waveFlat I) = 1 := by
  have hn : 0 ≤ (Real.sqrt (Fintype.card I : ℝ))⁻¹ := by positivity
  unfold waveNorm
  simp only [waveFlat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow, Real.sq_sqrt
      (Nat.cast_nonneg (Fintype.card I))]
  rw [mul_inv_cancel₀ (by positivity), Real.sqrt_one]

theorem wave_packet_unit {G I : Type} [Fintype G] [Fintype I] [DecidableEq I] [Nonempty I]
    (U : Matrix G I ℂ) (h : Uᴴ * U = 1) : waveNorm (wavePacket U) = 1 := by
  have he : waveNorm (wavePacket U)^2 = 1 := by
    rw [wavePacket, waveNorm_inner, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, h, Matrix.one_mulVec, ← waveNorm_inner, wave_flat_unit, one_pow]
  exact (sq_eq_one_iff.mp he).resolve_right (by linarith [waveNorm_nonneg (wavePacket U)])

end QuantumCommon
