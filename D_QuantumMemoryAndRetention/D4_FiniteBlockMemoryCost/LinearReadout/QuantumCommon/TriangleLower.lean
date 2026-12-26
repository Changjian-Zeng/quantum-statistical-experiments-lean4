import QuantumCommon.Core

/-! Lower triangularity of an inverse by forward substitution. -/
namespace QuantumCommon
open Matrix

theorem triangle_lower {d : ℕ} {C : Matrix (Fin d) (Fin d) ℂ}
    (hu : IsUnit C) (hz : ∀ i j, i < j → C i j = 0) :
    ∀ i j, i < j → C⁻¹ i j = 0 := by
  have hi := Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he (j : Fin d) (h : i ≤ j) : C i i * C⁻¹ i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
      rw [← hi, Matrix.mul_apply]
      symm
      refine Finset.sum_eq_single i ?_ (fun hn => (hn (Finset.mem_univ _)).elim)
      intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt|hgt
      · rw [ih k hlt j (lt_of_lt_of_le hlt h), mul_zero]
      · rw [hz i k hgt, zero_mul]
    have hn : C i i ≠ 0 := by
      intro hx
      have h := he i le_rfl
      simp [hx] at h
    intro j hj
    have h := he j hj.le
    rw [Matrix.one_apply_ne hj.ne] at h
    exact (mul_eq_zero.mp h).resolve_left hn

end QuantumCommon
