import QuantumCommon.WaveFar

/-! A Frobenius bound for correlations between two images. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F G I : Type} [Fintype F] [Fintype G] [Fintype I] {L : ℝ}

theorem target_frobenius (M : Matrix F G ℂ) (y : G → ℂ) (hl : 0 ≤ L)
    (hm : ∑ i, ∑ j, ‖M i j‖^2 ≤ L^2) :
    waveNorm (M *ᵥ y) ≤ L * waveNorm y := by
  classical
  apply le_of_sq_le_sq _ (mul_nonneg hl (waveNorm_nonneg _))
  rw [waveNorm_sq, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := psd_cauchy_schwarz (Matrix.PosSemidef.one (n := G) (R := ℂ)) y (star (M i))
  rw [Matrix.one_mulVec, Matrix.one_mulVec, star_star, mul_comm, ← waveNorm_inner] at h
  have hrow : (M i ⬝ᵥ star (M i)).re = ∑ j, ‖M i j‖^2 := by
    rw [dotProduct_comm, ← waveNorm_inner, waveNorm_sq]
  rw [hrow] at h
  exact h

theorem target_cross_bound (U : Matrix F G ℂ) (V : Matrix F I ℂ)
    (x : G → ℂ) (y : I → ℂ) (hl : 0 ≤ L)
    (hm : ∑ i, ∑ j, ‖(Uᴴ * V) i j‖^2 ≤ L^2) :
    waveReal (U *ᵥ x) (V *ᵥ y) ≤ L * (waveNorm x * waveNorm y) := by
  have he : waveReal (U *ᵥ x) (V *ᵥ y) = waveReal x ((Uᴴ * V) *ᵥ y) := by
    rw [waveReal, waveReal, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [he, mul_left_comm L]
  exact (wave_real_le _ _).trans (mul_le_mul_of_nonneg_left
    (target_frobenius _ _ hl hm) (waveNorm_nonneg _))

theorem target_isometry_norm [DecidableEq G] (U : Matrix F G ℂ) (hu : Uᴴ * U = 1)
    (x : G → ℂ) : waveNorm (U *ᵥ x) = waveNorm x := by
  have he : waveNorm (U *ᵥ x)^2 = waveNorm x^2 := by
    rw [waveNorm_inner, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hu, Matrix.one_mulVec, ← waveNorm_inner]
  exact le_antisymm (le_of_sq_le_sq he.le (waveNorm_nonneg _))
    (le_of_sq_le_sq he.ge (waveNorm_nonneg _))

end QuantumCommon
