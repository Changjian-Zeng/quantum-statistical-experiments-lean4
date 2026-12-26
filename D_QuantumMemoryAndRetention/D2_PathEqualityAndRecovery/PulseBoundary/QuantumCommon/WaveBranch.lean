import QuantumCommon.WaveBasic

/-! Preservation of inner products after summing over all outcomes. -/
namespace QuantumCommon
open Matrix

variable {F G J : Type} [Fintype F] [Fintype G] [Fintype J] [DecidableEq G]

theorem wave_inner_complex (K : J → Matrix F G ℂ)
    (hc : ∑ j, (K j)ᴴ * K j = 1) (x y : G → ℂ) :
    ∑ j, star (K j *ᵥ x) ⬝ᵥ (K j *ᵥ y) = star x ⬝ᵥ y := by
  simp only [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← dotProduct_sum, ← Matrix.sum_mulVec, hc, Matrix.one_mulVec]

theorem wave_inner (K : J → Matrix F G ℂ) (hc : ∑ j, (K j)ᴴ * K j = 1)
    (x y : G → ℂ) :
    ∑ j, (star (K j *ᵥ x) ⬝ᵥ (K j *ᵥ y)).re = (star x ⬝ᵥ y).re := by
  rw [← Complex.re_sum, wave_inner_complex K hc]

theorem wave_kraus (K : J → Matrix F G ℂ) (hc : ∑ j, (K j)ᴴ * K j = 1)
    (x : G → ℂ) : ∑ j, waveNorm (K j *ᵥ x) ^ 2 = waveNorm x ^ 2 := by
  simpa only [waveNorm_inner] using wave_inner K hc x x

end QuantumCommon
