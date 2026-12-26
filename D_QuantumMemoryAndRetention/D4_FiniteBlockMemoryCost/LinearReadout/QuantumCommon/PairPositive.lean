import QuantumCommon.PairEffect

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

theorem pair_phase (c : ℂ) : ∃ w : ℂ, w * star w = 1 ∧ (‖c‖:ℂ) * w = c := by
  by_cases hc : c = 0
  · exact ⟨1,by simp,by simp [hc]⟩
  have hn : (‖c‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  refine ⟨c / (‖c‖:ℂ), ?_, mul_div_cancel₀ _ hn⟩
  rw [star_div₀, show star (‖c‖:ℂ) = (‖c‖:ℂ) by simp, div_mul_div_comm,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two]
  exact div_self (mul_ne_zero hn hn)

theorem pair_positive (v w : F → ℂ) (h : ‖c‖ ≤ δ) :
    (pairEffect v w δ c).PosSemidef := by
  obtain ⟨z,hz,hc⟩ := pair_phase c
  have hh : pairEffect v w δ c =
      ((δ-‖c‖:ℝ):ℂ) • (vecProj v + vecProj w) +
      (‖c‖:ℂ) • vecProj (z • v + w) := by
    have hs : (‖c‖:ℂ) * star z = star c := by
      simpa only [star_mul',show star (‖c‖:ℂ) = (‖c‖:ℂ) by simp] using congrArg star hc
    ext i j
    simp only [pairEffect,Matrix.add_apply, Matrix.smul_apply,vecProj_apply,
      Matrix.vecMulVec_apply,Pi.star_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      star_add,star_mul',Complex.ofReal_sub]
    linear_combination -(v i * star (w j)) * hc - (w i * star (v j)) * hs -
      (‖c‖:ℂ) * v i * star (v j) * hz
  rw [hh]
  exact ((vecProj_posSemidef v).add (vecProj_posSemidef w) |>.smul
    (by exact_mod_cast sub_nonneg.mpr h)).add ((vecProj_posSemidef (z • v + w)).smul
      (by exact_mod_cast norm_nonneg c))

theorem pair_upper (v w : F → ℂ) (h : 2 * ‖c‖ ≤ δ) :
    pairEffect v w δ c ≤ ((3/2*δ:ℝ):ℂ) • vecProj v + ((3/2*δ:ℝ):ℂ) • vecProj w := by
  have h' : ‖-c‖ ≤ δ/2 := by rw [norm_neg]; linarith
  rw [← sub_nonneg]
  refine (pair_positive v w h').nonneg.trans_eq ?_
  ext i j
  simp [pairEffect,Matrix.vecMulVec_apply]
  ring

end QuantumCommon
