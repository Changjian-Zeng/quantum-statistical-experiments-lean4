import QuantumCommon.TargetFilterEntry
import QuantumCommon.TargetAngles

/-! Direct correlation estimate for vectors supported below the two cutoffs. -/
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

variable {h : ℕ} {c s A B E t u : ℝ}

private theorem undo_filter (A : ℝ) (x : Fin (h+1) → ℂ) :
    targetD A h *ᵥ (targetD (-A) h *ᵥ x) = x := by
  funext i
  rw [targetD, targetD, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, ← mul_assoc,
    ← Complex.ofReal_mul, ← exp_add, neg_neg, neg_mul, neg_add_cancel, exp_zero,
    Complex.ofReal_one, one_mul]

private theorem filter_self (A : ℝ) (h : ℕ) : (targetD A h)ᴴ = targetD A h := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [targetD, conjTranspose_apply, diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
  · simp [targetD, conjTranspose_apply, h, Ne.symm h]

private theorem inverse_norm (x : Fin (h+1) → ℂ) (ha : 0 ≤ A)
    (hx : ∀ i, x i ≠ 0 → (i.val:ℝ) ≤ t) :
    waveNorm (targetD (-A) h *ᵥ x) ≤ exp (A*t) * waveNorm x := by
  apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (waveNorm_nonneg _))
  rw [waveNorm_sq, mul_pow, waveNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [targetD, Matrix.mulVec_diagonal, neg_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_pow]
  by_cases hi : x i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hx i hi) ha)) 2) (sq_nonneg _)

theorem target_filter_rectangle (x y : Fin (h+1) → ℂ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : ∀ i, x i ≠ 0 → (i.val:ℝ) ≤ t)
    (hy : ∀ j, y j ≠ 0 → (j.val:ℝ) ≤ u)
    (hk : (targetFilter c s A B)ᴴ * targetFilter c s A B ≤
      (exp (-2*E) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    waveReal x (spinMatrix c s h *ᵥ y) ≤
      exp (A*t+B*u-E*h) * (waveNorm x * waveNorm y) := by
  let M := targetD A h * spinMatrix c s h * targetD B h
  let v := targetD (-A) h *ᵥ x
  let w := targetD (-B) h *ᵥ y
  have he : waveReal x (spinMatrix c s h *ᵥ y) = waveReal v (M *ᵥ w) := by
    have hv : targetD A h *ᵥ v = x := undo_filter A x
    have hw : targetD B h *ᵥ w = y := undo_filter B y
    rw [← hv, ← hw, waveReal, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, filter_self,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rfl
  rw [he]
  refine (wave_real_le _ _).trans ?_
  have hm := (target_filter_norm M (exp_pos _).le (target_filter_gram h hk) w).trans
    (mul_le_mul_of_nonneg_left (inverse_norm y hb hy) (exp_pos _).le)
  refine (mul_le_mul (inverse_norm x ha hx) hm (waveNorm_nonneg _)
    (mul_nonneg (exp_pos _).le (waveNorm_nonneg _))).trans_eq ?_
  rw [show A*t+B*u-E*h = A*t+B*u+ -E*h by ring, exp_add, exp_add]
  ring

end QuantumCommon
