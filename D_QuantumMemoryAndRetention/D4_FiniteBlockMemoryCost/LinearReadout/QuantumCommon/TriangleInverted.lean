import QuantumCommon.TriangleGram

/-! Inverse Gram comparison by congruence. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {d : ℕ} {C : Matrix (Fin d) (Fin d) ℂ}

theorem triangle_unit
    (hl : (((31/32:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ Cᴴ * C) :
    IsUnit C := by
  have hp := (Matrix.PosDef.one.smul
    (show (0:ℂ) < (((31/32:ℝ)^2:ℝ):ℂ) by exact_mod_cast
      (show (0:ℝ) < (31/32:ℝ)^2 by norm_num))).add_posSemidef
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hl))
  rw [add_comm, sub_add_cancel] at hp
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  rw [Matrix.det_mul] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (fun h0 => hd.ne_zero (by rw [h0, mul_zero])))

theorem triangle_inverted
    (hl : (((31/32:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ Cᴴ * C)
    (hh : Cᴴ * C ≤ (((33/32:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    (((32/33:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ C⁻¹ * (C⁻¹)ᴴ ∧
    C⁻¹ * (C⁻¹)ᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (triangle_unit hl)
  have hi := Matrix.mul_nonsing_inv C hu
  have hi' := Matrix.nonsing_inv_mul C hu
  constructor
  · have hc := triangle_gram (L := Cᴴ) (α := (33/32:ℝ)^2) (by norm_num)
      (by simpa only [conjTranspose_conjTranspose] using hh)
    rw [conjTranspose_conjTranspose] at hc
    have hs := (Matrix.nonneg_iff_posSemidef.mp
      (sub_nonneg.mpr hc)).mul_mul_conjTranspose_same C⁻¹
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.mul_assoc C⁻¹ C, hi', Matrix.one_mul, ← conjTranspose_mul, hi', conjTranspose_one] at hs
    have hz := (hs.smul (show (0:ℂ) ≤ (((32/33:ℝ)^2:ℝ):ℂ) by
      exact_mod_cast (show (0:ℝ) ≤ (32/33:ℝ)^2 by norm_num))).nonneg
    rw [smul_sub, smul_smul,
      show (((32/33:ℝ)^2:ℝ):ℂ) * (((33/32:ℝ)^2:ℝ):ℂ) = 1 by push_cast; norm_num,
      one_smul, sub_nonneg] at hz
    exact hz
  · have hs := (Matrix.nonneg_iff_posSemidef.mp
      (sub_nonneg.mpr hl)).conjTranspose_mul_mul_same C⁻¹
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc _ (Cᴴ * C), Matrix.mul_assoc Cᴴ, hi, Matrix.mul_one,
      ← conjTranspose_mul, hi, conjTranspose_one] at hs
    have hz := (hs.smul (show (0:ℂ) ≤ (((32/31:ℝ)^2:ℝ):ℂ) by
      exact_mod_cast (show (0:ℝ) ≤ (32/31:ℝ)^2 by norm_num))).nonneg
    rw [smul_sub, smul_smul,
      show (((32/31:ℝ)^2:ℝ):ℂ) * (((31/32:ℝ)^2:ℝ):ℂ) = 1 by push_cast; norm_num,
      one_smul, sub_nonneg] at hz
    have hu' := triangle_gram (L := (C⁻¹)ᴴ) (α := (32/31:ℝ)^2) (by norm_num)
      (by simpa only [conjTranspose_conjTranspose] using hz)
    simpa only [conjTranspose_conjTranspose] using hu'

end QuantumCommon
