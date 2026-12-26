import QuantumCommon.TriangleGram
import QuantumCommon.TriangleTrace

/-! A lower set of entries after two lower triangular changes of coordinates. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {d : ℕ}

private theorem adaptive_total (A : Matrix (Fin d) (Fin d) ℂ) :
    (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖^2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, triangle_diagonal]
  rw [Finset.sum_comm]

private theorem adaptive_left (A B : Matrix (Fin d) (Fin d) ℂ) {α : ℝ}
    (hA : Aᴴ * A ≤ (α:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    (∑ i, ∑ j, ‖(A * B) i j‖^2) ≤ α * ∑ i, ∑ j, ‖B i j‖^2 := by
  have hs := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hA)).conjTranspose_mul_mul_same B
  have ht := (Complex.le_def.mp hs.trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.zero_re, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at ht
  rw [← adaptive_total, ← adaptive_total]
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using ht

private theorem adaptive_right (A B : Matrix (Fin d) (Fin d) ℂ) {α : ℝ}
    (hA : Aᴴ * A ≤ (α:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    (∑ i, ∑ j, ‖(B * Aᴴ) i j‖^2) ≤ α * ∑ i, ∑ j, ‖B i j‖^2 := by
  have hs := adaptive_left A Bᴴ hA
  rw [← conjTranspose_conjTranspose A, ← conjTranspose_mul] at hs
  simp only [conjTranspose_apply, norm_star] at hs
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖B i j‖^2)]
  exact hs

theorem adaptive_mask (W : Fin d → Fin d → Prop) [DecidableRel W]
    (U L R : Matrix (Fin d) (Fin d) ℂ)
    (hd : ∀ i j p q, i ≤ p → j ≤ q → W p q → W i j)
    (hl : ∀ i j, i < j → L i j = 0) (hr : ∀ i j, i < j → R i j = 0)
    (hL : L * Lᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hR : R * Rᴴ ≤ (((32/31:ℝ)^2:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hU : (∑ i, ∑ j, if W i j then ‖U i j‖^2 else 0) ≤ 1/2048) :
    (∑ i, ∑ j, if W i j then ‖(L * U * Rᴴ) i j‖^2 else 0) ≤ (1/32:ℝ)^2 := by
  let B := Matrix.of fun i j => if W i j then U i j else 0
  have hB : (∑ i, ∑ j, ‖B i j‖^2) ≤ 1/2048 := by
    refine le_trans (le_of_eq ?_) hU
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : W i j <;> simp [B,h]
  have he (i j : Fin d) (h : W i j) : (L * U * Rᴴ) i j = (L * B * Rᴴ) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply (M := L * B)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases le_or_gt q j with hq|hq
    · apply congrArg (fun z => z * Rᴴ q j)
      rw [Matrix.mul_apply, Matrix.mul_apply (M := L) (N := B)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases le_or_gt p i with hp|hp
      · simp only [B, Matrix.of_apply, ite_eq_left (hd p q i j hp hq h)]
      · rw [hl i p hp, zero_mul, zero_mul]
    · rw [conjTranspose_apply, hr j q hq, star_zero, mul_zero, mul_zero]
  have h₁ := adaptive_left L B (triangle_gram (by norm_num) hL)
  have h₂ := adaptive_right R (L * B) (triangle_gram (by norm_num) hR)
  calc
    _ ≤ ∑ i, ∑ j, ‖(L * B * Rᴴ) i j‖^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : W i j
      · rw [ite_eq_left h, he i j h]
      · exact (ite_eq_right h).trans_le (sq_nonneg _)
    _ ≤ (32/31:ℝ)^2 * ∑ i, ∑ j, ‖(L * B) i j‖^2 := h₂
    _ ≤ (32/31:ℝ)^2 * ((32/31:ℝ)^2 * (1/2048)) :=
      mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
        (by positivity)
    _ ≤ _ := by norm_num

end QuantumCommon
