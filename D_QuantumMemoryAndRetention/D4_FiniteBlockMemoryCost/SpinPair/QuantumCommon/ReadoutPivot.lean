import QuantumCommon.Core

/-! Removing one positive component while preserving orthogonality. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F]

private theorem pivot_action (w y : F → ℂ) :
    vecProj w *ᵥ y = (star w ⬝ᵥ y) • w := by
  rw [vecProj, Matrix.vecMulVec_mulVec]
  ext j
  exact mul_comm _ _

private theorem pivot_square (w y : F → ℂ) :
    star y ⬝ᵥ (vecProj w *ᵥ y) = ((‖star w ⬝ᵥ y‖^2 : ℝ) : ℂ) := by
  rw [pivot_action, dotProduct_smul, smul_eq_mul, Matrix.star_dotProduct y w,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem readout_pivot {R : Matrix F F ℂ} (hr : R.PosSemidef) (x : F → ℂ) :
    ∃ w : F → ℂ, (R - vecProj w).PosSemidef ∧ (R - vecProj w) *ᵥ x = 0 ∧
      ∀ y, star x ⬝ᵥ (R *ᵥ y) = 0 → star w ⬝ᵥ y = 0 := by
  let r := (star x ⬝ᵥ (R *ᵥ x)).re
  have hr0 := Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg x)
  have he : star x ⬝ᵥ (R *ᵥ x) = (r : ℂ) := Complex.ext rfl hr0.2.symm
  rcases (show 0 ≤ r from hr0.1).eq_or_lt with hz | hp
  · have hx : R *ᵥ x = 0 := hr.dotProduct_mulVec_zero_iff.mp
      (by rw [he, ← hz, Complex.ofReal_zero])
    have h0 : vecProj (0 : F → ℂ) = 0 := by ext i j; simp [vecProj_apply]
    exact ⟨0, by simpa only [h0, sub_zero] using hr,
      by rw [h0, sub_zero, hx], fun y _ => by simp⟩
  let c := (Real.sqrt r)⁻¹
  let w := (c:ℂ) • (R *ᵥ x)
  have hw (y : F → ℂ) : star w ⬝ᵥ y = (c:ℂ) * (star x ⬝ᵥ (R *ᵥ y)) := by
    unfold w
    rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
      Matrix.star_mulVec, hr.isHermitian.eq, Matrix.dotProduct_mulVec]
  have hc : c^2 = r⁻¹ := by rw [show c = _ from rfl, inv_pow, Real.sq_sqrt hp.le]
  refine ⟨w, ?_, ?_, fun y h => by rw [hw, h, mul_zero]⟩
  · apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hr.isHermitian.sub (vecProj_posSemidef w).isHermitian)
    intro y
    rw [Matrix.sub_mulVec, dotProduct_sub, pivot_square, sub_nonneg]
    have hy := Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg y)
    apply Complex.le_def.mpr
    refine ⟨?_, hy.2⟩
    rw [Complex.ofReal_re, hw, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hc, ← div_eq_inv_mul, div_le_iff₀ hp]
    exact psd_cauchy_schwarz hr y x
  · have hh : ((c:ℂ) * (r:ℂ)) * (c:ℂ) = 1 := by
      have hrr : c*r*c = 1 := by
        rw [show c*r*c = c^2*r by ring, hc, inv_mul_cancel₀ hp.ne']
      exact_mod_cast hrr
    rw [Matrix.sub_mulVec, pivot_action, hw, he]
    unfold w
    rw [smul_smul, hh, one_smul, sub_self]

end QuantumCommon
