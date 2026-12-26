import TraceFamily
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace LieMemory
open AddCircle MeasureTheory Metric Filter Topology

variable {C : Set ℂ} {z : ℂ}

theorem cauchy_gap (w : ℂ) (t : BoundaryCircle) :
    ‖1 - fourier (-1) t * w‖ = dist (fourier 1 t) w := by
  have h : fourier (-1) t * fourier 1 t = 1 := by
    rw [← fourier_add,neg_add_cancel,fourier_zero]
  have hn : ‖fourier (-1) t‖ = 1 := Circle.norm_coe _
  rw [dist_eq_norm,← h,← mul_sub,norm_mul,hn,one_mul]

theorem cauchy_kernel_bound (hc : IsCompact C) (hz : z ∉ C) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball z r, ∀ t : BoundaryCircle, fourier 1 t ∈ C →
      r ≤ ‖1 - fourier (-1) t * w‖ ∧ ‖(1 - fourier (-1) t * w)⁻¹‖ ≤ r⁻¹ := by
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro w hw t ht
  have far : δ ≤ dist (fourier 1 t) z := le_of_not_gt fun h => sub (mem_ball.mpr h) ht
  have a : δ/2 ≤ ‖1 - fourier (-1) t * w‖ := by
    rw [cauchy_gap]
    linarith [dist_triangle (fourier 1 t) w z,mem_ball.mp hw]
  rw [norm_inv]
  exact ⟨a,(inv_le_inv₀ (lt_of_lt_of_le (half_pos hδ) a) (half_pos hδ)).mpr a⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {J : BoundaryCircle → E}

def cauchyField (J : BoundaryCircle → E) (z : ℂ) :=
  ∫ t, (1 - fourier (-1) t * z)⁻¹ • J t ∂circleLaw

theorem cauchyField_integrable (hj : Integrable J circleLaw) (hc : IsCompact C)
    (hs : ∀ᵐ t ∂circleLaw, fourier 1 t ∉ C → J t = 0) (hz : z ∉ C) :
    Integrable (fun t => (1 - fourier (-1) t * z)⁻¹ • J t) circleLaw := by
  obtain ⟨r,hr,h⟩ := cauchy_kernel_bound hc hz
  have hm : Measurable (fun t : BoundaryCircle => (1 - fourier (-1) t * z)⁻¹) := by
    fun_prop
  refine (hj.norm.const_mul r⁻¹).mono' (hm.aestronglyMeasurable.smul hj.aestronglyMeasurable) ?_
  filter_upwards [hs] with t ht
  by_cases ha : fourier 1 t ∈ C
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (h z (mem_ball_self hr) t ha).2 (norm_nonneg _)
  · simp [ht ha]

theorem cauchyField_deriv (hj : Integrable J circleLaw) (hc : IsCompact C)
    (hs : ∀ᵐ t ∂circleLaw, fourier 1 t ∉ C → J t = 0) (hz : z ∉ C) :
    HasDerivAt (cauchyField J)
      (∫ t, (fourier (-1) t / (1 - fourier (-1) t * z)^2) • J t ∂circleLaw) z := by
  obtain ⟨r,hr,h⟩ := cauchy_kernel_bound hc hz
  let F (w : ℂ) (t : BoundaryCircle) := (1 - fourier (-1) t * w)⁻¹ • J t
  let D (w : ℂ) (t : BoundaryCircle) :=
    (fourier (-1) t / (1 - fourier (-1) t * w)^2) • J t
  have m : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) circleLaw := by
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact (cauchyField_integrable hj hc hs hw).aestronglyMeasurable
  have dm : AEStronglyMeasurable (D z) circleLaw := by
    have q : Measurable (fun t : BoundaryCircle => fourier (-1) t /
        (1 - fourier (-1) t * z)^2) := by fun_prop
    exact q.aestronglyMeasurable.smul hj.aestronglyMeasurable
  have b : ∀ᵐ t ∂circleLaw, ∀ w ∈ ball z r, ‖D w t‖ ≤ (r⁻¹)^2 * ‖J t‖ := by
    filter_upwards [hs] with t ht w hw
    by_cases ha : fourier 1 t ∈ C
    · have he : ‖fourier (-1) t‖ = 1 := Circle.norm_coe _
      unfold D
      rw [norm_smul,norm_div,he,one_div,norm_pow,← inv_pow,← norm_inv]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (h w hw t ha).2 _) (norm_nonneg _)
    · simp [D,ht ha]
  have hd : ∀ᵐ t ∂circleLaw, ∀ w ∈ ball z r, HasDerivAt (fun v => F v t) (D w t) w := by
    filter_upwards [hs] with t ht w hw
    by_cases ha : fourier 1 t ∈ C
    · have hn := norm_pos_iff.mp (hr.trans_le (h w hw t ha).1)
      have g := (((hasDerivAt_id' w).const_mul (fourier (-1) t)).const_sub 1).inv hn
      simpa only [F,D,mul_one,neg_neg] using! g.smul_const (J t)
    · simpa only [F,D,ht ha,smul_zero] using hasDerivAt_const w (0 : E)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hr)
    m (cauchyField_integrable hj hc hs hz) dm b (hj.norm.const_mul ((r⁻¹)^2)) hd).2

theorem cauchyField_analytic [CompleteSpace E] (hj : Integrable J circleLaw)
    (hc : IsCompact C) (hs : ∀ᵐ t ∂circleLaw, fourier 1 t ∉ C → J t = 0)
    (hz : z ∉ C) : AnalyticAt ℂ (cauchyField J) z := by
  have h : DifferentiableOn ℂ (cauchyField J) Cᶜ :=
    fun _ hw => (cauchyField_deriv hj hc hs hw).differentiableAt.differentiableWithinAt
  exact h.analyticOnNhd hc.isClosed.isOpen_compl z hz

end LieMemory
