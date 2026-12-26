import QuantumCommon.UnequalEffect
import QuantumCommon.PairColumn
import QuantumCommon.PairPositive

/-! Rescaling the input columns of a two-dimensional branch. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped MatrixOrder ComplexOrder

variable {F : Type} {s t : ℝ} {c : ℂ}

def unequalBranch (a b : F → ℂ) (s t : ℝ) (c : ℂ) : Matrix (Fin 2) F ℂ :=
  pairBranch ((Real.sqrt s : ℂ) • a) ((Real.sqrt t : ℂ) • b) 1
    (c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)))

theorem unequal_scale (hs : 0 < s) (ht : 0 < t) (hc : 4 * ‖c‖^2 ≤ s * t) :
    2 * ‖c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ))‖ ≤ 1 := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hs), abs_of_pos (Real.sqrt_pos.mpr ht),
    ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul, ← Real.sqrt_mul hs.le]
  exact Real.le_sqrt_of_sq_le (by linarith only [hc])

private theorem unequal_projection (a : F → ℂ) (hs : 0 < s) :
    vecProj ((Real.sqrt s : ℂ) • a) = (s : ℂ) • vecProj a := by
  have he : (Real.sqrt s : ℂ) * (Real.sqrt s : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]
  ext i j
  simp only [vecProj_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul',
    show star (Real.sqrt s : ℂ) = (Real.sqrt s : ℂ) by simp]
  linear_combination (a i * star (a j)) * he

private theorem unequal_rescale (a b : F → ℂ) (hs : 0 < s) (ht : 0 < t) :
    pairEffect ((Real.sqrt s : ℂ) • a) ((Real.sqrt t : ℂ) • b) 1
      (c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ))) = unequalEffect a b s t c := by
  have h₁ : c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)) *
      ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)) = c := by
    exact div_mul_cancel₀ _ (mul_ne_zero
      (by exact_mod_cast (Real.sqrt_pos.mpr hs).ne')
      (by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'))
  have h₂ : star (c / ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ))) *
      ((Real.sqrt s : ℂ) * (Real.sqrt t : ℂ)) = star c := by
    simpa only [star_mul', show star (Real.sqrt s : ℂ) = (Real.sqrt s : ℂ) by simp,
      show star (Real.sqrt t : ℂ) = (Real.sqrt t : ℂ) by simp] using congrArg star h₁
  rw [pairEffect, unequal_projection a hs, unequal_projection b ht, Complex.ofReal_one,
    one_smul, one_smul]
  ext i j
  simp only [unequalEffect, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
    show star (Real.sqrt s : ℂ) = (Real.sqrt s : ℂ) by simp,
    show star (Real.sqrt t : ℂ) = (Real.sqrt t : ℂ) by simp]
  linear_combination (a i * star (b j)) * h₁ + (b i * star (a j)) * h₂

theorem unequal_gram (a b : F → ℂ) (hs : 0 < s) (ht : 0 < t) (hc : 4 * ‖c‖^2 ≤ s * t) :
    (unequalBranch a b s t c)ᴴ * unequalBranch a b s t c = unequalEffect a b s t c := by
  unfold unequalBranch
  rw [pair_branch_gram _ _ zero_lt_one (unequal_scale hs ht hc), unequal_rescale a b hs ht]

theorem unequal_upper (a b : F → ℂ) (hs : 0 < s) (ht : 0 < t) (hc : 4 * ‖c‖^2 ≤ s * t) :
    unequalEffect a b s t c ≤ ((3/2*s : ℝ) : ℂ) • vecProj a + ((3/2*t : ℝ) : ℂ) • vecProj b := by
  rw [← unequal_rescale a b hs ht]
  refine (pair_upper _ _ (unequal_scale hs ht hc)).trans_eq ?_
  rw [unequal_projection a hs, unequal_projection b ht, smul_smul, smul_smul, mul_one,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]

end QuantumCommon
