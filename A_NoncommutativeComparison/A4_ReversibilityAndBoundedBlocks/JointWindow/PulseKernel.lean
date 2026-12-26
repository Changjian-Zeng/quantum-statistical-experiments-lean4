import KernelDecay
import Mathlib.Analysis.Complex.Poisson

noncomputable section
namespace LieMemory
open MeasureTheory AddCircle Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} {w : ℂ}

omit [CompleteSpace E] in
theorem pulse_circle_integral (g : ℂ → E) :
    (∫ t, g (fourier 1 t) ∂circleLaw) = Real.circleAverage g 0 1 := by
  have circ (x : ℝ) : fourier 1 (x : BoundaryCircle) =
      circleMap 0 1 (2 * Real.pi * x) := by
    rw [fourier_coe_apply,circleMap,zero_add,Complex.ofReal_one,one_mul]
    push_cast
    congr 1
    ring
  change (∫ t : AddCircle (1:ℝ), g (fourier 1 t) ∂haarAddCircle) = _
  rw [integral_haarAddCircle,inv_one,one_smul,
    ← AddCircle.integral_preimage (1:ℝ) 0,zero_add,← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [circ]
  rw [intervalIntegral.integral_comp_mul_left (fun y => g (circleMap 0 1 y))
    Real.two_pi_pos.ne',mul_zero,mul_one]
  rfl

theorem pulse_poisson_inner (ha : AnalyticOnNhd ℂ F (ball 0 1))
    (hw : ‖w‖ < 1) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∫ t, poissonKernel 0 w (fourier 1 t) • F (r * fourier 1 t) ∂circleLaw) =
      F (r * w) := by
  let G (v : ℂ) := F (r * v)
  have h : AnalyticOnNhd ℂ G (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have hrz : (r:ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le hz).trans_lt hr'
    exact (ha _ hrz).comp (f := fun u : ℂ => (r:ℂ)*u)
      (analyticAt_const.mul analyticAt_id)
  have hd : DiffContOnCl ℂ G (ball 0 1) :=
    h.differentiableOn.diffContOnCl_ball (Set.Subset.refl _)
  have hm : w ∈ ball (0 : ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  exact (pulse_circle_integral (poissonKernel 0 w • G)).trans
    (hd.circleAverage_poissonKernel_smul hm)

theorem pulse_density (hw : ‖w‖ < 1) :
    Continuous (fun t : BoundaryCircle => poissonKernel 0 w (fourier 1 t)) ∧
    ∀ t : BoundaryCircle, 0 ≤ poissonKernel 0 w (fourier 1 t) := by
  simp only [poissonKernel,sub_zero,circle_first_norm]
  constructor
  · exact continuous_const.div ((((fourier (T := 1) 1).continuous.sub
      continuous_const).norm).pow 2) (fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr (fun h => hw.ne ((congrArg norm h).symm.trans (circle_first_norm t))))))
  · intro t
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hw.le _))
      (sq_nonneg _)

theorem pulse_poisson_integral (ha : AnalyticOnNhd ℂ F (ball 0 1))
    (hb : ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < 1 → ‖F z‖ ≤ C)
    {U : BoundaryCircle → E}
    (hu : ∀ᵐ t ∂circleLaw, Tendsto (fun r : ℝ => F (r * fourier 1 t))
      (𝓝[<] 1) (𝓝 (U t))) (hw : ‖w‖ < 1) :
    Integrable (fun t => poissonKernel 0 w (fourier 1 t) • U t) circleLaw ∧
    (∫ t, poissonKernel 0 w (fourier 1 t) • U t ∂circleLaw) = F w := by
  obtain ⟨C,hC⟩ := hb
  let q (r : ℝ) := if 0 < r ∧ r < 1 then r else 1/2
  have hq (r : ℝ) : 0 < q r ∧ q r < 1 := by
    unfold q
    split
    · assumption
    · norm_num
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, q r = r := by
    filter_upwards [(lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr ht
    exact ite_eq_left ⟨hr,ht⟩
  let p (t : BoundaryCircle) := poissonKernel 0 w (fourier 1 t)
  have hc : Continuous p := (pulse_density hw).1
  have hi : Integrable (fun t => ‖p t‖ * C) circleLaw :=
    hc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.mul_const C
  let g (r : ℝ) (t : BoundaryCircle) := p t • F (q r * fourier 1 t)
  have hg (r : ℝ) (t : BoundaryCircle) : ‖(q r : ℂ) * fourier 1 t‖ < 1 := by
    rw [norm_mul,circle_first_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hq r).1]
    exact (hq r).2
  have hm (r : ℝ) : AEStronglyMeasurable (g r) circleLaw := by
    have c : Continuous (g r) := by
      apply hc.smul
      rw [continuous_iff_continuousAt]
      intro t
      have ht : (q r : ℂ) * fourier 1 t ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball,dist_zero_right]
        exact hg r t
      have hv : ContinuousAt (fun u : BoundaryCircle => (q r : ℂ) * fourier 1 u) t :=
        (continuous_const.mul (fourier (T := 1) 1).continuous).continuousAt
      exact (ha _ ht).continuousAt.comp (f := fun u : BoundaryCircle =>
        (q r : ℂ) * fourier 1 u) hv
    exact c.aestronglyMeasurable
  have ht : ∀ᵐ t ∂circleLaw, Tendsto (fun r => g r t) (𝓝[<] 1) (𝓝 (p t • U t)) := by
    filter_upwards [hu] with t h
    exact (tendsto_const_nhds (x := p t) |>.smul h).congr'
      (he.mono fun r hr => by simp only [g,hr])
  have hB (r : ℝ) (t : BoundaryCircle) : ‖g r t‖ ≤ ‖p t‖ * C := by
    unfold g
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _ (hg r t)) (norm_nonneg _)
  constructor
  · refine hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm ht) ?_
    filter_upwards [ht] with t h
    exact le_of_tendsto h.norm (Eventually.of_forall fun r => hB r t)
  have h := tendsto_integral_filter_of_dominated_convergence (fun t => ‖p t‖ * C)
    (Eventually.of_forall hm) (Eventually.of_forall fun r => ae_of_all _ (hB r)) hi ht
  apply tendsto_nhds_unique h
  have hr : Tendsto q (𝓝[<] (1:ℝ)) (𝓝 1) := (tendsto_id.mono_right nhdsWithin_le_nhds).congr' (he.mono fun r hr => hr.symm)
  have hw' : Tendsto (fun r => (q r : ℂ) * w) (𝓝[<] 1) (𝓝 w) := by
    simpa only [Function.comp_apply,Complex.ofReal_one,one_mul] using!
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const w
  exact ((ha _ (by rwa [mem_ball,dist_zero_right])).continuousAt.tendsto.comp hw').congr
    fun r => (pulse_poisson_inner ha hw (hq r).1 (hq r).2).symm

end LieMemory
