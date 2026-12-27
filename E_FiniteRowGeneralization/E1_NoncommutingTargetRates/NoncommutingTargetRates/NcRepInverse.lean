import Mathlib

namespace NoncommutingTargetRates
open Matrix Finset
open scoped Matrix.Norms.Operator NNReal
variable {T S : Type} [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    {P : Matrix T T ℝ} {e : ℝ}

theorem rep_row_le (P : Matrix T T ℝ) (i : T) : (∑ j, |P i j|) ≤ ‖P‖ := by
  rw [linfty_opNorm_def]
  have h : (∑ j, ‖P i j‖₊) ≤ univ.sup (fun k => ∑ j, ‖P k j‖₊) := le_sup (f := fun k => ∑ j, ‖P k j‖₊) (mem_univ i)
  simpa using (NNReal.coe_le_coe.mpr h)

theorem rep_norm_le (he : 0 ≤ e) (h : ∀ i, (∑ j, |P i j|) ≤ e) : ‖P‖ ≤ e := by
  rw [linfty_opNorm_def]
  lift e to ℝ≥0 using he
  apply NNReal.coe_le_coe.mpr
  refine Finset.sup_le fun i _ => NNReal.coe_le_coe.mp ?_
  simpa using h i

theorem rep_cut (P : Matrix T T ℝ) (f : S → T) (hf : Function.Injective f) :
    ‖P.submatrix f f - 1‖ ≤ ‖P - 1‖ := by
  have h : P.submatrix f f - 1 = (P - 1).submatrix f f := by
    rw [submatrix_sub]
    simp only [Pi.sub_apply,Matrix.submatrix_one f hf]
  rw [h]
  apply rep_norm_le (norm_nonneg _)
  intro i
  apply le_trans _ (rep_row_le _ (f i))
  simp only [submatrix_apply]
  rw [← sum_image (f := fun j => |(P-1) (f i) j|) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact abs_nonneg _)

theorem rep_inverse (h : ‖P - 1‖ ≤ e) (he : e ≤ 1/2) :
    IsUnit P.det ∧ ‖P⁻¹ - 1‖ ≤ 2*e ∧ ‖P⁻¹‖ ≤ 1 + 2*e := by
  have hs : ‖1 - P‖ < 1 := by rw [norm_sub_rev]; linarith
  have hinv : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp
    (by simpa using isUnit_one_sub_of_norm_lt_one hs)
  have h₀ : ‖P⁻¹‖ ≤ 1 + ‖P⁻¹ - 1‖ := by
    have ho : ‖(1 : Matrix T T ℝ)‖ ≤ 1 := by
      apply rep_norm_le zero_le_one
      intro i
      simp [Matrix.one_apply,apply_ite abs]
    simpa only [add_sub_cancel] using
      (norm_add_le (1 : Matrix T T ℝ) (P⁻¹ - 1)).trans (add_le_add_left ho _)
  have ht : ‖P⁻¹ - 1‖ ≤ ‖P⁻¹‖ * e := by
    calc
      _ = ‖P⁻¹ * (1 - P)‖ := by rw [mul_sub,mul_one,Matrix.nonsing_inv_mul P hinv]
      _ ≤ ‖P⁻¹‖ * ‖1-P‖ := norm_mul_le _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rwa [norm_sub_rev]) (norm_nonneg _)
  have hq : ‖P⁻¹‖ ≤ 2 := by nlinarith [norm_nonneg P⁻¹]
  have hb := ht.trans (mul_le_mul_of_nonneg_right hq ((norm_nonneg _).trans h))
  exact ⟨hinv,hb,by linarith⟩

end NoncommutingTargetRates
