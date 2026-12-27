import CompleteReturn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
namespace LieMemory
open Complex

noncomputable def stripCoordinate (z : ℂ) : ℂ := tan (Real.pi * z / 4)

theorem strip_cos_difference (z : ℂ) :
    ‖cos (Real.pi * z / 4)‖ ^ 2 - ‖sin (Real.pi * z / 4)‖ ^ 2 =
      Real.cos (Real.pi / 2 * z.re) := by
  have h (w : ℂ) : ‖cos w‖ ^ 2 - ‖sin w‖ ^ 2 = Real.cos (2 * w.re) := by
    apply Complex.ofReal_injective
    rw [ofReal_cos, ← add_conj, cos_add, cos_conj, sin_conj, mul_conj, mul_conj,
      normSq_eq_norm_sq, normSq_eq_norm_sq, ofReal_sub]
  rw [h, div_ofNat_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  congr 1
  ring

theorem strip_sin_lt_cos {z : ℂ} (hz : |z.re| < 1) :
    ‖sin (Real.pi * z / 4)‖ < ‖cos (Real.pi * z / 4)‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sub_pos, strip_cos_difference]
  apply Real.cos_pos_of_mem_Ioo
  rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (half_pos Real.pi_pos)]
  exact mul_lt_of_lt_one_right (half_pos Real.pi_pos) hz

theorem stripCoordinate_norm {z : ℂ} (hz : |z.re| < 1) : ‖stripCoordinate z‖ < 1 := by
  have h := strip_sin_lt_cos hz
  rw [stripCoordinate, tan_eq_sin_div_cos, norm_div]
  exact (div_lt_one ((norm_nonneg _).trans_lt h)).mpr h

theorem stripCoordinate_analytic {z : ℂ} (hz : |z.re| < 1) :
    AnalyticAt ℂ stripCoordinate z := by
  have hc := norm_pos_iff.mp ((norm_nonneg _).trans_lt (strip_sin_lt_cos hz))
  have ha : AnalyticAt ℂ (fun w : ℂ => Real.pi * w / 4) z := by fun_prop
  have ht : AnalyticAt ℂ tan (Real.pi * z / 4) := by
    rw [show tan = sin / cos from funext tan_eq_sin_div_cos]
    exact analyticAt_sin.div analyticAt_cos hc
  exact ht.comp (f := fun w : ℂ => Real.pi * w / 4) ha

theorem stripCoordinate_zero : stripCoordinate 0 = 0 := by
  simp [stripCoordinate]

theorem stripCoordinate_deriv : HasDerivAt stripCoordinate ((Real.pi : ℂ) / 4) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).div_const (4 : ℂ)
  have ht := Complex.hasDerivAt_tan (x := Real.pi * id (0 : ℂ) / 4) (by simp)
  have H := ht.comp (h := fun w : ℂ => Real.pi * id w / 4) 0 h
  simp only [id_eq, mul_zero, zero_div, cos_zero, one_pow, div_one, one_mul, mul_one] at H
  exact H

theorem stripCoordinate_edge {z : ℂ} (hz : |z.re| = 1) : ‖stripCoordinate z‖ = 1 := by
  let w : ℂ := Real.pi * z / 4
  have he : ‖cos w‖ = ‖sin w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply sub_eq_zero.mp
    rw [strip_cos_difference]
    rcases eq_or_eq_neg_of_abs_eq hz with h | h <;> simp [h, Real.cos_pi_div_two]
  have hp : ‖cos w‖ ≠ 0 := by
    intro hc
    have hs := norm_eq_zero.mp (he.symm.trans hc)
    have e := Complex.sin_sq_add_cos_sq w
    simp [hs, norm_eq_zero.mp hc] at e
  change ‖tan w‖ = 1
  rw [tan_eq_sin_div_cos, norm_div, ← he, div_self hp]

theorem stripCoordinate_right (u : ℝ) :
    ‖stripCoordinate (1 + I * u)‖ = 1 := by
  apply stripCoordinate_edge
  simp

theorem stripCoordinate_left (u : ℝ) :
    ‖stripCoordinate (-1 + I * u)‖ = 1 := by
  apply stripCoordinate_edge
  simp

end LieMemory
