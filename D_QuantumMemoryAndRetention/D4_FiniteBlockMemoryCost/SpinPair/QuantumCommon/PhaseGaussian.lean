import QuantumCommon.PhaseModulus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace QuantumCommon
open Real MeasureTheory

theorem phase_gaussian_bound {f : ℝ → ℂ} {H V : ℝ} (hH : 0 ≤ H) (hV : 0 < V)
    (hf : ∀ t, |t| ≤ π → ‖f t‖ ≤ H * exp (-V * (1-cos t))) :
    ‖∫ t in -π..π, f t‖ ≤ 2*π * (H * (√(π/8) / √V)) := by
  let b := V * (2 / π^2)
  have hb : 0 < b := by unfold b; positivity
  have hπ : -π ≤ π := by linarith [pi_pos]
  have hint := integrable_exp_neg_mul_sq hb
  have hcont : IntervalIntegrable (fun t : ℝ => H * exp (-b*t^2)) volume (-π) π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  calc
    _ ≤ ∫ t in -π..π, H * exp (-b*t^2) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hπ _ hcont
      refine ae_of_all _ (fun t ht => ?_)
      have ht' := abs_le.mpr ⟨ht.1.le,ht.2⟩
      refine (hf t ht').trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hH)
      dsimp [b]
      linarith only [mul_le_mul_of_nonneg_left (cos_le_one_sub_mul_cos_sq ht') hV.le]
    _ ≤ H * ∫ t : ℝ, exp (-b*t^2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hπ]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hint (ae_of_all _ (fun t => (exp_pos _).le))) hH
    _ = _ := by
      rw [integral_gaussian, show π/b = (2*π)^2 * ((π/8)/V) by
        unfold b; field_simp; ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), Real.sqrt_div (by positivity)]
      ring

theorem phase_coeff_bound {c s r : ℝ} (h j i : ℕ)
    (hr : 0 < r) (ha : 0 < c+s*r) (hb : 0 < s-c*r)
    (hv : 0 < phaseCurvature c s r h j) :
    |spinCoeff c s h j i| * r^i ≤ phaseHeight c s r h j *
      (√(π/8) / √(phaseCurvature c s r h j)) := by
  have hf := phase_gaussian_bound (H := phaseHeight c s r h j)
    (by unfold phaseHeight; positivity) hv (fun t _ => phase_modulus h j i ha hb t)
  rw [phase_integral, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : 0 < 2*π), abs_mul, abs_of_pos (pow_pos hr _)] at hf
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2*π)).mp hf

theorem phase_entry_bound {c s r : ℝ} (h j i : ℕ)
    (hr : 0 < r) (ha : 0 < c+s*r) (hb : 0 < s-c*r)
    (hv : 0 < phaseCurvature c s r h j) :
    |spinEntry c s h i j| ≤
      √((h.choose j:ℝ) / (h.choose i:ℝ)) * phaseHeight c s r h j *
      (√(π/8) / √(phaseCurvature c s r h j)) / r^i := by
  rw [le_div_iff₀ (pow_pos hr _), spinEntry, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (phase_coeff_bound h j i hr ha hb hv) (Real.sqrt_nonneg _)

end QuantumCommon
