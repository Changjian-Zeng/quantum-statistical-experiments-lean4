import LineFamilies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.AddCircle

namespace LieMemory
open MeasureTheory AddCircle
open scoped ComplexConjugate Real

theorem circle_first_norm (t : BoundaryCircle) : ‖fourier 1 t‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem circle_chord_origin (t : BoundaryCircle) : ‖t‖ ≤ ‖fourier 1 t - 1‖ := by
  let v := AddCircle.equivIco (1 : ℝ) (-1/2) t
  let x : ℝ := v.val
  have hx : |x| ≤ 1/2 := by
    have h : -1/2 ≤ x ∧ x < -1/2 + 1 := v.property
    rw [abs_le]
    constructor <;> linarith
  have ht : (x : BoundaryCircle) = t := AddCircle.coe_equivIco
  have hx' : ‖(x : BoundaryCircle)‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rwa [abs_one])
  have hE : fourier 1 (x : BoundaryCircle) = Complex.exp (Complex.I * ↑(2 * π * x)) := by
    rw [fourier_coe_apply, Int.cast_one, Complex.ofReal_one, div_one, mul_one,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  rw [← ht, hx', hE, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * π * x / 2 = π * x by ring, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h : |π * x| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hs
  linarith [abs_nonneg x]

theorem circle_chord_lower (t s : BoundaryCircle) :
    dist t s ≤ ‖fourier 1 t - fourier 1 s‖ := by
  have h : fourier 1 (t - s) * fourier 1 s = fourier 1 t := by
    rw [fourier_one, fourier_one, ← Circle.coe_mul, ← toCircle_add, sub_add_cancel, fourier_one]
  rw [dist_eq_norm]
  refine (circle_chord_origin _).trans_eq ?_
  calc
    _ = ‖(fourier 1 (t - s) - 1) * fourier 1 s‖ := by
      rw [norm_mul, circle_first_norm, mul_one]
    _ = _ := by rw [sub_mul, h, one_mul]

theorem disk_real_ratio {w : ℂ} (hw : ‖w‖ < 1) :
    ((1 - w)⁻¹ + conj ((1 - w)⁻¹) - 1).re =
      (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  have hn : Complex.normSq (1 - w) ≠ 0 := by
    refine (Complex.normSq_pos.mpr (sub_ne_zero.mpr ?_)).ne'
    intro he
    rw [← he, norm_one] at hw
    exact lt_irrefl _ hw
  simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.inv_re,
    Complex.one_re, ← Complex.normSq_eq_norm_sq]
  rw [← add_div, sub_eq_iff_eq_add]
  field_simp
  rw [Complex.normSq_sub, Complex.normSq_one, one_mul, Complex.conj_re]
  ring

theorem disk_kernel_ratio {z : ℂ} (hz : ‖z‖ < 1) (t : BoundaryCircle) :
    ‖diskKernel z t‖ = (1 - ‖z‖ ^ 2) / ‖fourier 1 t - z‖ ^ 2 := by
  have hw : ‖fourier (-1) t * z‖ = ‖z‖ := by
    rw [norm_mul, fourier_neg, Complex.norm_conj, circle_first_norm, one_mul]
  have hd : ‖1 - fourier (-1) t * z‖ = ‖fourier 1 t - z‖ := by
    have he : fourier 1 t * fourier (-1) t = 1 := by
      rw [← fourier_add, add_neg_cancel, fourier_zero]
    calc
      _ = ‖fourier 1 t * (1 - fourier (-1) t * z)‖ := by
        rw [norm_mul, circle_first_norm, one_mul]
      _ = _ := by rw [mul_sub, mul_one, ← mul_assoc, he, one_mul]
  have H := disk_real_ratio (hw.trans_lt hz)
  rw [diskKernel_norm hz]
  simpa only [diskKernel, map_inv₀, map_sub, map_one, map_mul, ← fourier_neg, neg_neg,
    hw, hd] using H

theorem disk_decay {z : ℂ} {s : BoundaryCircle} {C : ℝ}
    (hc : 0 ≤ C) (hz : ‖z‖ < 1) (ha : ‖z - fourier 1 s‖ ≤ C * (1 - ‖z‖))
    (t : BoundaryCircle) :
    ‖diskKernel z t‖ ≤ 2 * (C + 2)^2 * (1 - ‖z‖) / ((1 - ‖z‖) + dist t s)^2 := by
  have hr : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have h₁ := norm_sub_norm_le (fourier 1 t) z
  rw [circle_first_norm] at h₁
  have h₂ : dist t s ≤ ‖fourier 1 t - z‖ + ‖z - fourier 1 s‖ := by
    refine (circle_chord_lower t s).trans ?_
    simpa only [dist_eq_norm] using dist_triangle (fourier 1 t) z (fourier 1 s)
  have h₃ : (1 - ‖z‖) + dist t s ≤ (C + 2) * ‖fourier 1 t - z‖ := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ hc]
  have h₄ := hr.trans_le h₁
  have h₅ : 0 < (1 - ‖z‖) + dist t s := by positivity
  rw [disk_kernel_ratio hz, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2 * (1 - ‖z‖)) * ((C + 2) * ‖fourier 1 t - z‖)^2 := by
      exact mul_le_mul (by nlinarith [sq_nonneg (1 - ‖z‖)])
        (pow_le_pow_left₀ h₅.le h₃ _) (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem circle_centered_map (s : BoundaryCircle) :
    MeasurePreserving (fun x : ℝ => (x : BoundaryCircle) + s)
      (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) circleLaw := by
  have h := AddCircle.measurePreserving_mk 1 (-1 / 2)
  rw [show (-1/2 : ℝ) + 1 = 1 / 2 by norm_num, volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one, one_smul] at h
  exact (measurePreserving_add_right circleLaw s).comp h

theorem circle_centered_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : BoundaryCircle → E) (s : BoundaryCircle) :
    (∫ t, g t ∂circleLaw) = ∫ x : ℝ in (-1 / 2)..(1 / 2), g ((x : BoundaryCircle) + s) := by
  have h := AddCircle.intervalIntegral_preimage 1 (-1/2) (fun t => g (t + s))
  rw [show (-1/2 : ℝ) + 1 = 1 / 2 by norm_num, integral_add_right_eq_self,
      volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
  exact h.symm

theorem disk_error_identity {z : ℂ} (hz : ‖z‖ < 1) {f : BoundaryCircle → ℂ}
    (hf : Integrable f circleLaw)
    (hp : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂circleLaw) = 0)
    (s : BoundaryCircle) :
    diskSeries f z - f s = ∫ t, diskKernel z t * (f t - f s) ∂circleLaw := by
  have hc : ‖conj z‖ < 1 := by rwa [Complex.norm_conj]
  have h : Integrable (fun t => diskKernel z t * f t) circleLaw := by
    have hm := disk_cauchy_integrable hf hz (-1)
    have ht := disk_cauchy_integrable hf hc 1
    simpa only [diskKernel, sub_mul, add_mul, one_mul, Pi.add_def, Pi.sub_def]
      using (hm.add ht).sub hf
  simp only [mul_sub]
  rw [integral_sub h ((diskKernel_integrable hz).mul_const (f s)), integral_mul_const,
      diskKernel_mass hz, one_mul, diskSeries_poisson hf hp hz]

theorem disk_error_le {z : ℂ} {s : BoundaryCircle} {C : ℝ}
    (hc : 0 ≤ C) (hz : ‖z‖ < 1) (ha : ‖z - fourier 1 s‖ ≤ C * (1 - ‖z‖))
    {f : BoundaryCircle → ℂ} (hf : Integrable f circleLaw)
    (hp : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂circleLaw) = 0) :
    ‖diskSeries f z - f s‖ ≤ ∫ t, 2 * (C + 2)^2 * (1 - ‖z‖) /
      ((1 - ‖z‖) + dist t s)^2 * ‖f t - f s‖ ∂circleLaw := by
  have hr : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  let g : C(BoundaryCircle, ℝ) :=
    ⟨fun t => 2 * (C + 2)^2 * (1 - ‖z‖) / ((1 - ‖z‖) + dist t s)^2,
      continuous_const.div (by fun_prop) (fun t => by positivity)⟩
  have hi : Integrable (fun t => ‖f t - f s‖) circleLaw := by
    simpa only [Pi.sub_def] using (hf.sub (integrable_const (f s))).norm
  rw [disk_error_identity hz hf hp]
  refine norm_integral_le_of_norm_le
    (hi.bdd_mul (f := fun t => g t) (c := ‖g‖) g.continuous.aestronglyMeasurable
      (ae_of_all _ g.norm_coe_le_norm)) (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (disk_decay hc hz ha t) (norm_nonneg _)

theorem disk_error_centered {z : ℂ} {s : BoundaryCircle} {C : ℝ}
    (hc : 0 ≤ C) (hz : ‖z‖ < 1) (ha : ‖z - fourier 1 s‖ ≤ C * (1 - ‖z‖))
    {f : BoundaryCircle → ℂ} (hf : Integrable f circleLaw)
    (hp : ∀ n : ℤ, 0 < n → (∫ t, fourier n t * f t ∂circleLaw) = 0) :
    ‖diskSeries f z - f s‖ ≤ ∫ x : ℝ in (-1/2)..(1/2), 2 * (C + 2)^2 * (1 - ‖z‖) /
      ((1 - ‖z‖) + |x|)^2 * ‖f ((x : BoundaryCircle) + s) - f s‖ := by
  refine (disk_error_le hc hz ha hf hp).trans_eq ?_
  rw [circle_centered_integral _ s]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)] at hx
  have hx' : |x| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  simp only [dist_eq_norm, add_sub_cancel_right, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hx']

end LieMemory
