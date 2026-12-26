import QuantumCommon.PhaseTail

noncomputable section
namespace QuantumCommon
open Real MeasureTheory

private theorem phase_real_integral {f : ℝ → ℂ} (hf : Continuous f)
    {H V : ℝ} (hH : 0 ≤ H) (hv : 0 < V)
    (hw : phaseWidth V ≤ 1)
    (h₀ : ∀ t, |t| ≤ 1/√V → H/4 ≤ (f t).re)
    (h₁ : ∀ t, |t| ≤ π → 0 ≤ (f t).re + phaseTail H V t) :
    H/4 * (1/√V) ≤ (∫ t in -π..π, f t).re := by
  let w := 1/√V
  let g (t : ℝ) := (f t).re + phaseTail H V t
  have hw₀ : 0 < w := by unfold w; positivity
  have hw₁ : w ≤ π := (phase_width_le.trans hw).trans (by linarith [pi_gt_three])
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    Continuous.intervalIntegrable (by unfold g phaseTail; fun_prop) a b
  have hg : 0 ≤ᵐ[volume.restrict (Set.Ioc (-π) π)] g := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    exact ae_of_all _ (fun t ht => h₁ t (abs_le.mpr ⟨ht.1.le, ht.2⟩))
  have hw' : -w ≤ w := by linarith
  have hC : (w - -w)*(H/4) ≤ ∫ t in -π..π, g t := by
    calc
      _ = ∫ _t in -w..w, H/4 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ t in -w..w, g t := by
        refine intervalIntegral.integral_mono_on hw' intervalIntegrable_const (hi _ _) ?_
        intro t ht
        exact le_add_of_le_of_nonneg (h₀ t (abs_le.mpr ht)) (by unfold phaseTail; positivity)
      _ ≤ _ := intervalIntegral.integral_mono_interval (neg_le_neg hw₁) hw' hw₁ hg (hi _ _)
  have hr : (∫ t in -π..π, (f t).re) = (∫ t in -π..π, f t).re := by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
      intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
    exact integral_re (hf.intervalIntegrable (-π) π).1
  unfold g at hC
  rw [intervalIntegral.integral_add (f := fun t => (f t).re) (g := phaseTail H V)
    ((Complex.continuous_re.comp hf).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by unfold phaseTail; fun_prop) _ _), hr] at hC
  unfold w at hC
  linarith only [hC, phase_tail_integral hH hv, mul_nonneg hH (by positivity : 0 ≤ 1 / √V)]

theorem phase_coeff_lower {c s r : ℝ} {h j i : ℕ}
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) (hi : phaseDrift c s r h j = i)
    (hv : 0 < phaseCurvature c s r h j)
    (hw : phaseWidth (phaseCurvature c s r h j) ≤ 1)
    (he : phaseRemainder c s r h j * phaseWidth (phaseCurvature c s r h j)^3 ≤ 1/4) :
    phaseHeight c s r h j * ((1/(8*π)) / √(phaseCurvature c s r h j)) ≤
      spinCoeff c s h j i * r^i := by
  have hf := phase_real_integral (f := phaseProduct c s r h j i)
    (by unfold phaseProduct; fun_prop) (by unfold phaseHeight; positivity) hv hw
    (fun _ => phase_core_real ha hb hi hv hw he) (fun _ => phase_tail_real ha hb hi hv hw he)
  rw [phase_integral, Complex.ofReal_re] at hf
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * π)).mp
  refine le_trans (le_of_eq ?_) hf
  field_simp
  ring

end QuantumCommon
