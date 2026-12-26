import QuantumCommon.WavePacket

/-! Real overlaps of equal-amplitude superpositions. -/
namespace QuantumCommon
open Matrix

variable {G I : Type} [Fintype G] [Fintype I]

theorem wave_packet_overlap (U V : Matrix G I ℂ) :
    waveReal (wavePacket U) (wavePacket V) =
      (∑ i, ∑ j, ((Uᴴ * V) i j).re) / (Fintype.card I : ℝ) := by
  rw [waveReal, wavePacket, wavePacket, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [waveFlat, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  rw [mul_left_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]

theorem wave_packet_pair [Nonempty I] (U V : Matrix G I ℂ) {a : ℝ}
    (h : ∀ i j, a ≤ ((Uᴴ * V) i j).re) :
    (Fintype.card I : ℝ) * a ≤ waveReal (wavePacket U) (wavePacket V) := by
  rw [wave_packet_overlap, le_div_iff₀ (by positivity)]
  have hs : (∑ _i : I, ∑ _j : I, a) ≤ ∑ i, ∑ j, ((Uᴴ * V) i j).re :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [mul_comm _ (Fintype.card I : ℝ)]
  exact hs

end QuantumCommon
