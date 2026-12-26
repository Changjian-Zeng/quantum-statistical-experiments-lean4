import QuantumCommon.Core

/-! A two-sided Gram estimate for a small matrix perturbation of the identity. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

theorem triangle_bounds {d : ℕ} {C : Matrix (Fin d) (Fin d) ℂ}
    (h : (C-1)ᴴ * (C-1) ≤ (((1/32:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    (((31/32:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ Cᴴ * C ∧
    Cᴴ * C ≤ (((33/32:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hs := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  let I := (1 : Matrix (Fin d) (Fin d) ℂ)
  let a := (((1/32:ℝ):ℂ) • I)
  have ha : aᴴ = a := by simp [a, I]
  have hi : Iᴴ = I := conjTranspose_one
  constructor
  · have hp := ((Matrix.posSemidef_conjTranspose_mul_self (a + (C - I))).smul
      (show (0:ℂ) ≤ 32 by norm_num)).add (hs.smul (show (0:ℂ) ≤ 31 by norm_num))
    rw [← sub_nonneg]
    convert hp.nonneg using 1
    simp only [conjTranspose_add, ha, conjTranspose_sub, hi, a, I,
      Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · have hp := ((Matrix.posSemidef_conjTranspose_mul_self (a - (C - I))).smul
      (show (0:ℂ) ≤ 32 by norm_num)).add (hs.smul (show (0:ℂ) ≤ 33 by norm_num))
    rw [← sub_nonneg]
    convert hp.nonneg using 1
    simp only [conjTranspose_sub, ha, hi, a, I,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring

end QuantumCommon
