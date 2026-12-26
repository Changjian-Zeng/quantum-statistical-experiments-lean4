import QuantumCommon.AtAngleSpec
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1800000

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]

def atAngleMask (w : I → ℝ) (t : ℝ) : Sq I :=
  diagonal fun i => if w i = t then (1:ℂ) else 0

omit [Fintype I] in
theorem atAngle_mask_herm (w : I → ℝ) (t : ℝ) : (atAngleMask w t).IsHermitian := by
  ext i j : 1
  by_cases e : i = j
  · subst j
    simp [atAngleMask]
  · simp [atAngleMask, diagonal_apply_ne _ e, diagonal_apply_ne _ (Ne.symm e)]

theorem atAngle_mask_mul (w : I → ℝ) (t u : ℝ) :
    atAngleMask w t * atAngleMask w u = if t = u then atAngleMask w t else 0 := by
  rw [atAngleMask, atAngleMask, diagonal_mul_diagonal]
  by_cases e : t = u
  · subst u
    simp only [ite_true]
    congr 1
    funext i
    split <;> simp
  · rw [ite_eq_right e]
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp only [diagonal_apply_eq]
      by_cases hh : w i = t <;> simp [hh, e]
    · simp [h]

omit [Fintype I] in
theorem atAngle_mask_ne (w : I → ℝ) (t : ℝ) (h : ∃ i, w i = t) :
    atAngleMask w t ≠ 0 := by
  obtain ⟨i,hi⟩ := h
  intro e
  have he := congrArg (fun A : Sq I => A i i) e
  simp [atAngleMask,hi] at he

omit [Fintype I] in
theorem atAngle_mask_sum (w : I → ℝ) (v : α → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hv : ∀ i, 0 < v i) (hi : Function.Injective v)
    (hc : ∀ j, 0 < w j → ∃ i, v i = w j) :
    (∑ i, (v i : ℂ) • atAngleMask w (v i)) = diagonal (fun j => (w j : ℂ)) := by
  classical
  ext j k : 1
  rw [Matrix.sum_apply]
  by_cases hj : j = k
  · subst k
    simp only [Matrix.smul_apply, smul_eq_mul, atAngleMask, diagonal_apply_eq]
    rcases (hw j).eq_or_lt with he | hp
    · simp [← he, (show ∀ i, (0:ℝ) ≠ v i from fun i => (hv i).ne)]
    obtain ⟨i,hj⟩ := hc j hp
    rw [Finset.sum_eq_single i]
    · simp [hj]
    · intro l _ hl
      rw [ite_eq_right (show w j ≠ v l from fun e => hl (hi (e.symm.trans hj.symm))), mul_zero]
    · simp
  · simp [Matrix.smul_apply, atAngleMask, hj]

theorem atAngle_rotate (U : Sq I) (hu : Uᴴ * U = 1) (A B : Sq I) :
    (U*A*Uᴴ) * (U*B*Uᴴ) = U*(A*B)*Uᴴ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]

end QuantumCommon
