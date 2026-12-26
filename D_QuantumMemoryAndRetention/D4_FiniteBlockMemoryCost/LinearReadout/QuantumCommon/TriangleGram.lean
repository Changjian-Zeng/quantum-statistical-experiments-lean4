import QuantumCommon.Core

/-! Transferring a spectral upper bound between the two Gram matrices. -/
namespace QuantumCommon
open Matrix
open scoped MatrixOrder ComplexOrder

theorem triangle_gram {I : Type} [Fintype I] [DecidableEq I] {L : Matrix I I ℂ}
    {α : ℝ} (hα : 0 < α) (hL : L * Lᴴ ≤ (α:ℂ) • (1 : Matrix I I ℂ)) :
    Lᴴ * L ≤ (α:ℂ) • (1 : Matrix I I ℂ) := by
  let S := (α:ℂ) • (1 : Matrix I I ℂ) - Lᴴ * L
  have hs : Sᴴ = S := by simp [S]
  have h := (Matrix.posSemidef_conjTranspose_mul_self S).add
    ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hL)).conjTranspose_mul_mul_same L)
  have he : Sᴴ * S + Lᴴ * ((α:ℂ) • (1 : Matrix I I ℂ) - L * Lᴴ) * L = (α:ℂ) • S := by
    rw [hs]
    simp only [S, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, smul_sub]
    abel
  rw [he] at h
  have hpos : 0 < (α:ℂ) := by exact_mod_cast hα
  have hc := (h.smul (inv_nonneg.mpr hpos.le)).nonneg
  rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hc
  exact sub_nonneg.mp hc

end QuantumCommon
