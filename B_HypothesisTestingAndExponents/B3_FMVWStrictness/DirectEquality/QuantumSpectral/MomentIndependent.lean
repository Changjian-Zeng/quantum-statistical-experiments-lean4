import QuantumSpectral.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! Real independence of Hermitian matrices persists over the complex numbers. -/
namespace QuantumSpectral
open Matrix

theorem moment_independent {ι α : Type} [Fintype ι] {v : ι → Mat α}
    (hh : ∀ i, (v i).IsHermitian) (hl : LinearIndependent ℝ v) :
    LinearIndependent ℂ v := by
  have split (z : ℂ) (A : Mat α) : (2 * z.re) • A = z • A + star z • A := by
    rw [← add_smul]
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have h : ((2 * z.re : ℝ) : ℂ) = z + star z := by
      apply Complex.ext <;> simp [two_mul]
    rw [h]
  have real_part (f : ι → ℂ) (hf : ∑ i, f i • v i = 0) (i : ι) : (f i).re = 0 := by
    have hs := congrArg Matrix.conjTranspose hf
    simp only [conjTranspose_sum, conjTranspose_smul, (hh _).eq, conjTranspose_zero] at hs
    have h : ∑ j, (2 * (f j).re) • v j = 0 := by
      simp only [split, Finset.sum_add_distrib, hf, hs, add_zero]
    exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hl) _ h i)).resolve_left
      (by norm_num)
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  have hi : ∑ j, (Complex.I * f j) • v j = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, hf, smul_zero]
  apply Complex.ext
  · exact real_part f hf i
  · simpa using real_part (fun j => Complex.I * f j) hi i

end QuantumSpectral
