import QuantumCommon.TriangleGeometry

/-! A single aggregate error bound suffices for the triangular construction. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {d : ℕ}

private theorem adaptive_trace (X A : Matrix (Fin d) (Fin d) ℂ)
    (hx : Xᴴ * X = 1) (hx' : X * Xᴴ = 1)
    (hc : ∑ i, ∑ t, ‖A t i - X t i‖^2 ≤ (1/32:ℝ)^2) :
    (Xᴴ * A - 1)ᴴ * (Xᴴ * A - 1) ≤
      (((1/32:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have he : Xᴴ * A - 1 = Xᴴ * (A-X) := by rw [Matrix.mul_sub, hx]
  rw [he, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc X, hx', Matrix.one_mul]
  let E := A-X
  have hs : (Eᴴ * E).trace.re ≤ (1/32:ℝ)^2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, triangle_diagonal]
    exact hc
  refine le_trans ((loewnerLE_iff_le _ _).mp
    (psd_le_trace_re_smul_one (Matrix.posSemidef_conjTranspose_mul_self E))) ?_
  rw [← sub_nonneg, ← sub_smul, ← Complex.ofReal_sub]
  exact (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hs)).nonneg

private theorem adaptive_le_diag {A B : Matrix (Fin d) (Fin d) ℂ} (h : A ≤ B) (i : Fin d) :
    (A i i).re ≤ (B i i).re := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).diag_nonneg (i := i)
  have hr := (Complex.le_def.mp hs).1
  rw [Matrix.sub_apply, Complex.sub_re, Complex.zero_re, sub_nonneg] at hr
  exact hr

theorem adaptive_geometry (X A : Matrix (Fin d) (Fin d) ℂ)
    (hx : Xᴴ * X = 1) (hx' : X * Xᴴ = 1)
    (hc : ∑ i, ∑ t, ‖A t i - X t i‖^2 ≤ (1/32:ℝ)^2)
    (hz : ∀ i j, i < j → (Xᴴ * A) i j = 0) :
    let L := (Xᴴ * A)⁻¹
    A * Aᴴ ≤ (2:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
    IsUnit (Xᴴ * A) ∧
    L * Lᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ∧
    (∀ i j, i < j → L i j = 0) ∧
    (∀ i, (32/33:ℝ)^2 ≤ ∑ t, ‖(X * Lᴴ) t i‖^2 ∧
      ∑ t, ‖(X * Lᴴ) t i‖^2 ≤ (32/31:ℝ)^2) := by
  let L := (Xᴴ * A)⁻¹
  obtain ⟨hl,hh⟩ := triangle_bounds (adaptive_trace X A hx hx' hc)
  obtain ⟨hl',hh'⟩ := triangle_inverted hl hh
  have hu := triangle_unit hl
  refine ⟨?_, hu, hh', triangle_lower hu hz, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc X, hx', Matrix.one_mul] at hh
    have ha := triangle_gram (L := Aᴴ) (α := (33/32:ℝ)^2) (by norm_num)
      (by simpa only [conjTranspose_conjTranspose] using hh)
    rw [conjTranspose_conjTranspose] at ha
    refine ha.trans ?_
    rw [← sub_nonneg, ← sub_smul]
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.one.smul
    exact_mod_cast (show (0:ℝ) ≤ 2 - (33/32:ℝ)^2 by norm_num)
  · have hg : (X * Lᴴ)ᴴ * (X * Lᴴ) = L * Lᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Xᴴ, hx, Matrix.one_mul]
    intro i
    rw [← triangle_diagonal, hg]
    exact ⟨by simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] using adaptive_le_diag hl' i, by simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] using adaptive_le_diag hh' i⟩

end QuantumCommon
