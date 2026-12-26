import AiryDecay

noncomputable section
namespace AiryTail
open Set Filter Topology MeasureTheory Real

def scale (x : ℝ) := √(√x)

def weight (v : ℝ) := exp (-1 * v ^ 2)

def kernel (x v : ℝ) := weight v * cos ((v / scale x)^3 / 3)

def normalized (x : ℝ) := ∫ v : ℝ, kernel x v

def oscillatory (x : ℝ) := ∫ t : ℝ, exp (-√x * t^2) * cos (t^3 / 3)

theorem scale_pos {x : ℝ} (hx : 0 < x) : 0 < scale x := by unfold scale; positivity

theorem scale_top : Tendsto scale atTop atTop := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop

theorem weight_integral : ∫ v : ℝ, weight v = √π := by
  simpa only [weight,div_one] using integral_gaussian 1

theorem kernel_bound (x v : ℝ) : ‖kernel x v‖ ≤ weight v := by
  have e : 0 ≤ weight v := (exp_pos _).le
  rw [kernel,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg e]
  exact mul_le_of_le_one_right e (abs_cos_le_one _)

theorem kernel_limit (v : ℝ) : Tendsto (fun x => kernel x v) atTop (𝓝 (weight v)) := by
  have l : Tendsto (fun x => v / scale x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop scale_top
  have a : Tendsto (fun x => (v / scale x)^3/3) atTop (𝓝 0) := by
    simpa using (l.pow 3).div_const 3
  have b : Tendsto (fun x => cos ((v / scale x)^3/3)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.tendsto 0).comp a
  simpa [kernel] using (tendsto_const_nhds (x := weight v)).mul b

theorem normalized_limit : Tendsto normalized atTop (𝓝 (√π)) := by
  rw [← weight_integral]
  refine tendsto_integral_filter_of_dominated_convergence (F := kernel) weight ?_ ?_
    (integrable_exp_neg_mul_sq (show (0:ℝ) < 1 by norm_num)) ?_
  · exact Eventually.of_forall fun x =>
      (show Continuous (kernel x) from by unfold kernel weight; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => Eventually.of_forall (kernel_bound x))
  exact Eventually.of_forall kernel_limit

theorem oscillatory_eq {x : ℝ} (hx : 0 < x) : oscillatory x = normalized x / scale x := by
  have e (t : ℝ) : exp (-√x * t^2) * cos (t^3 / 3) = kernel x (scale x * t) := by
    have h : scale x^2 = √x := Real.sq_sqrt (sqrt_nonneg _)
    rw [kernel,weight,mul_pow,h,mul_div_cancel_left₀ _ (scale_pos hx).ne']
    ring_nf
  unfold oscillatory
  simp_rw [e]
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr (scale_pos hx)),smul_eq_mul,
    div_eq_inv_mul,normalized]

theorem oscillatory_limit : Tendsto oscillatory atTop (𝓝 0) := by
  apply (normalized_limit.div_atTop scale_top).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (oscillatory_eq hx).symm

theorem oscillatory_pos : ∀ᶠ x in atTop, 0 < oscillatory x := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    normalized_limit.eventually_const_lt (Real.sqrt_pos.mpr pi_pos)] with x hx hp
  rw [oscillatory_eq hx]
  exact div_pos hp (scale_pos hx)

end AiryTail
