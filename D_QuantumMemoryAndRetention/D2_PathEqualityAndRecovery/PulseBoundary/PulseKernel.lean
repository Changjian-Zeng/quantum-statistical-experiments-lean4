import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace QuantumCommon
open MeasureTheory Filter Topology Metric

variable {α E : Type} [MeasurableSpace α] {μ : Measure α}
  [NormedRing E] [NormedAlgebra ℂ E] [NormedSpace ℝ E]
  {p q : α → ℂ} {G H : α → E} {W : ℂ → E} {w : ℂ}

def centeredKernel (q : α → ℂ) (G H : α → E) (W : ℂ → E) (z : ℂ) (t : α) :=
  (1 - q t * z)⁻¹ • (G t - W z * H t)

theorem centered_continuity (hg : Integrable G μ) (hh : Integrable H μ)
    (hq : Measurable q) (gap : ∀ t z, ‖1 - q t * z‖ = dist (p t) z)
    (he : ∀ᵐ t ∂μ, 0 < (p t).re → G t = W (p t) * H t)
    (hne : ∀ᵐ t ∂μ, p t ≠ w) (hw : 0 < w.re) (hd : ContDiffAt ℝ 1 W w) :
    ContinuousAt (fun z => ∫ t, centeredKernel q G H W z t ∂μ) w := by
  obtain ⟨K,U,hU,hK⟩ := hd.exists_lipschitzOnWith
  have hc := hd.continuousAt
  have ht : {z : ℂ | 0 < z.re} ∈ 𝓝 w :=
    Complex.continuous_re.continuousAt (lt_mem_nhds hw)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU ht)
  let B := ‖W w‖ + 1
  have hB : 0 ≤ B := by unfold B; positivity
  let D (t : α) := (K:ℝ) * ‖H t‖ + (δ/2)⁻¹ * (‖G t‖ + B * ‖H t‖)
  have hi : Integrable D μ :=
    (hh.norm.const_mul _).add ((hg.norm.add (hh.norm.const_mul _)).const_mul _)
  refine continuousAt_of_dominated (F := centeredKernel q G H W) ?_ ?_ hi ?_
  · refine Eventually.of_forall fun z => ?_
    have hm : Measurable (fun t => (1 - q t * z)⁻¹) := by fun_prop
    exact hm.aestronglyMeasurable.smul
      (hg.aestronglyMeasurable.sub (aestronglyMeasurable_const.mul hh.aestronglyMeasurable))
  · have hn : ∀ᶠ z in 𝓝 w, ‖W z‖ < B :=
      hc.norm.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [ball_mem_nhds w (half_pos hδ),hn] with z hz hb
    filter_upwards [he] with t h
    rw [centeredKernel,norm_smul,norm_inv,gap]
    have hz' := mem_ball.mp hz
    by_cases near : dist (p t) w < δ
    · have hp := hsub (mem_ball.mpr near)
      have ha := hsub (mem_ball.mpr (show dist z w < δ by linarith))
      have hl := hK.dist_le_mul _ hp.1 _ ha.1
      rw [dist_eq_norm] at hl
      rw [h hp.2,← sub_mul]
      apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ (δ/2)⁻¹ * (‖G t‖ + B * ‖H t‖) by positivity))
      by_cases hz₀ : dist (p t) z = 0
      · rw [hz₀,inv_zero,zero_mul]; positivity
      rw [inv_mul_le_iff₀ (lt_of_le_of_ne dist_nonneg (Ne.symm hz₀))]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans_eq
        (by ring))
    · have hdist : δ/2 ≤ dist (p t) z := by
        linarith [dist_triangle (p t) z w]
      apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ (K:ℝ) * ‖H t‖ by positivity))
      exact mul_le_mul ((inv_le_inv₀ ((half_pos hδ).trans_le hdist) (half_pos hδ)).mpr hdist)
        ((norm_sub_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _))))) (norm_nonneg _) (by positivity)
  · filter_upwards [hne] with t h
    have hn : 1 - q t * w ≠ 0 := norm_ne_zero_iff.mp (by rw [gap]; exact dist_ne_zero.mpr h)
    have hc' : ContinuousAt (fun z => 1 - q t * z) w := by fun_prop
    exact (hc'.inv₀ hn).smul (continuousAt_const.sub (hc.mul continuousAt_const))

end QuantumCommon
