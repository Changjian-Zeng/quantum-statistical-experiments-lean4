import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
namespace QuantumCommon
open Filter Topology

theorem pulse_word_root (w : ℂ) (hw : w ≠ 0) {m : ℕ} (hm : 2 ≤ m) :
    ∃ z : ℂ, 0 ≤ z.re ∧ z^m = w := by
  have hl : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm' : (0:ℝ) < m := by linarith
  have he : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨Complex.exp (Complex.log w / m),?_,?_⟩
  · rw [Complex.exp_re]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.log_im]
    have h₁ := Complex.neg_pi_lt_arg w
    have h₂ := Complex.arg_le_pi w
    have hp := mul_le_mul_of_nonneg_left hl Real.pi_pos.le
    exact ⟨(le_div_iff₀ hm').mpr (by linarith), (div_le_iff₀ hm').mpr (by linarith)⟩
  · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ he, Complex.exp_log hw]

theorem pulse_word_direction {g : ℂ} (hg : g ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (h₁ : m = 1 → g.re = 0) :
    ∃ z : ℂ, 0 ≤ z.re ∧ (z^m*g).re < 0 := by
  by_cases h : m = 1
  · refine ⟨-g⁻¹,?_,?_⟩
    · simp [Complex.inv_re,h₁ h]
    rw [h,pow_one,neg_mul,inv_mul_cancel₀ hg]
    simp
  obtain ⟨z,hz,he⟩ := pulse_word_root (-g⁻¹) (by simp [hg]) (show 2 ≤ m by omega)
  refine ⟨z,hz,?_⟩
  rw [he,neg_mul,inv_mul_cancel₀ hg]
  simp

end QuantumCommon
