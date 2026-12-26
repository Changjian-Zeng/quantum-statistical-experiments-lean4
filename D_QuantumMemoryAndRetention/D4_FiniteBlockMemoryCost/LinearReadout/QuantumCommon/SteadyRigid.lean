import QuantumCommon.SteadyStrip
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.AbsMax

/-! A tangent disk estimate and rigidity at the left boundary of the strip. -/
noncomputable section
namespace QuantumCommon
open Metric Filter Real InnerProductSpace
open scoped Topology

private theorem tangent_kernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (Complex.re ∘ herglotzRieszKernel c w) (sphere c R) := by
  have hne : ∀ z ∈ sphere c R, z - c - (w - c) ≠ 0 := by
    intro z hz h
    have he := sub_eq_zero.mp h
    have hlt := mem_ball_iff_norm.mp hw
    rw [← he, mem_sphere_iff_norm.mp hz] at hlt
    exact lt_irrefl _ hlt
  simp only [Function.comp_def, herglotzRieszKernel_def]
  fun_prop

private theorem tangent_mono {u : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hcu : ContinuousOn u (sphere c R)) (hw : w ∈ ball c R)
    (hn : ∀ z ∈ sphere c R, 0 ≤ u z) :
    circleAverage (((R - ‖w - c‖) / (R + ‖w - c‖)) • u) c R ≤
      circleAverage ((Complex.re ∘ herglotzRieszKernel c w) • u) c R := by
  have hr := pos_of_mem_ball hw
  apply circleAverage_mono
  · exact (continuousOn_const.smul hcu).circleIntegrable hr.le
  · exact ((tangent_kernel hw).smul hcu).circleIntegrable hr.le
  rw [abs_of_pos hr]
  intro z hz
  exact mul_le_mul_of_nonneg_right (le_re_herglotzRieszKernel hz hw) (hn z hz)

private theorem tangent_average {u : ℂ → ℝ} {c w : ℂ} {R : ℝ}
    (hu : HarmonicOnNhd u (closedBall c R)) (hw : w ∈ ball c R)
    (hn : ∀ z ∈ sphere c R, 0 ≤ u z) :
    ((R - ‖w - c‖) / (R + ‖w - c‖)) * u c ≤ u w := by
  have hr := pos_of_mem_ball hw
  have h := tangent_mono (hu.continuousOn.mono sphere_subset_closedBall) hw hn
  have ha : circleAverage u c R = u c :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hr])
  rwa [circleAverage_smul, ha, smul_eq_mul, hu.circleAverage_re_herglotzRieszKernel_smul hw] at h

private theorem tangent_slope {g : ℂ → ℂ} {d : ℂ}
    (hd : Differentiable ℂ g) (hd' : HasDerivAt g d 0) (he : g 0 = 1)
    (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖g z‖ ≤ 1)
    {R : ℝ} (hR : 0 < R) (hr : R ≤ 1/2) :
    1 - (g R).re ≤ 2 * R * (-d.re) := by
  let u := fun z : ℂ => 1 - (g z).re
  have hu : HarmonicOnNhd u (closedBall (R:ℂ) R) := by
    intro z _
    have hf : Differentiable ℂ (fun y => 1 - g y) := differentiable_const _ |>.sub hd
    simpa only [u, Complex.sub_re, Complex.one_re] using (hf.analyticAt z).harmonicAt_re
  have hn (z : ℂ) (hz : z ∈ sphere (R:ℂ) R) : 0 ≤ u z := by
    have ht := Complex.abs_re_le_norm (z - (R:ℂ))
    rw [mem_sphere_iff_norm.mp hz, Complex.sub_re, Complex.ofReal_re, abs_le] at ht
    exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb z (by linarith) (by linarith)))
  have hdx : HasDerivAt g d ((0:ℝ):ℂ) := by simpa using hd'
  have hdu : HasDerivAt (fun t : ℝ => u t) (-d.re) 0 :=
    hdx.real_of_complex.const_sub 1
  refine ge_of_tendsto (hdu.tendsto_slope_zero_right.const_mul (2*R)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with x hx hx'
  have h₀ : 0 < x := hx
  have h₁ : x < R := hx'
  have hn' : ‖(x:ℂ) - R‖ = R - x := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr h₁)]
    ring
  have hw : (x:ℂ) ∈ ball (R:ℂ) R := by rw [mem_ball_iff_norm, hn']; linarith
  have h := tangent_average hu hw hn
  rw [hn', sub_sub_cancel] at h
  have hi : 0 ≤ u R := sub_nonneg.mpr ((Complex.re_le_norm _).trans (hb R hR.le (by
    rw [Complex.ofReal_re]; linarith)))
  have hg : x / (2*R) * u R ≤ u x :=
    le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left h₀.le (by linarith) (by linarith)) hi) h
  have hz : u 0 = 0 := by simp [u,he]
  simp only [zero_add, Complex.ofReal_zero, hz, sub_zero, smul_eq_mul]
  change u R ≤ 2 * R * (x⁻¹ * u x)
  field_simp at hg ⊢
  linarith

variable {I : Type} [Fintype I]

/-- The deficit in the interior is controlled by the inward derivative. -/
theorem steady_strip_deficit (a : I → ℂ) (l : I → ℝ)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖stripScalar a l z‖ ≤ 1)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖stripScalar a l z‖ ≤ 1)
    (he : stripScalar a l 0 = 1) {R : ℝ} (hR : 0 < R) (hr : R ≤ 1/2) :
    1 - (stripScalar a l R).re ≤ 2 * R * (-(∑ i, a i * (l i : ℂ)).re) :=
  tangent_slope (fun z => (strip_scalar_deriv a l z).differentiableAt)
    (steady_strip_deriv a l h0 h1 he).1 he (steady_strip a l h0 h1) hR hr

/-- Equality in the normal derivative forces the entire exponential sum to be constant. -/
theorem steady_strip_rigid (a : I → ℂ) (l : I → ℝ)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖stripScalar a l z‖ ≤ 1)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖stripScalar a l z‖ ≤ 1)
    (he : stripScalar a l 0 = 1) (hz : (∑ i, a i * (l i : ℂ)).re = 0) :
    ∀ z : ℂ, stripScalar a l z = 1 := by
  let c := ((1/2:ℝ):ℂ)
  have hc : 0 < c.re ∧ c.re < 1 := by norm_num [c]
  have hm : 1 ≤ (stripScalar a l c).re := by
    have h := steady_strip_deficit a l h0 h1 he (R := 1/2) (by norm_num) le_rfl
    rw [hz] at h
    unfold c
    linarith
  have hmax : IsLocalMax (norm ∘ stripScalar a l) c := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hc.1 hc.2)] with y hy
    exact (steady_strip a l h0 h1 y (le_of_lt hy.1) (le_of_lt hy.2)).trans
      (hm.trans (Complex.re_le_norm _))
  have hd : Differentiable ℂ (stripScalar a l) :=
    fun z => (strip_scalar_deriv a l z).differentiableAt
  have ha : AnalyticOnNhd ℂ (stripScalar a l) Set.univ := fun z _ => hd.analyticAt z
  have hs : stripScalar a l = fun _ => stripScalar a l c :=
    ha.eq_of_eventuallyEq analyticOnNhd_const
      (Complex.eventually_eq_of_isLocalMax_norm (Eventually.of_forall hd) hmax)
  intro z
  exact (congrFun hs z).trans ((congrFun hs 0).symm.trans he)

end QuantumCommon
