import LineFamilies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace LieMemory
open Complex Filter Topology
open scoped Real

theorem stripCoordinate_edge_analytic {w : ℂ} (hw : |w.re| = 1) :
    AnalyticAt ℂ stripCoordinate w := by
  have hc : cos (π * w / 4) ≠ 0 := by
    intro h
    have he := stripCoordinate_edge hw
    rw [stripCoordinate, tan_eq_sin_div_cos, h, div_zero, norm_zero] at he
    exact zero_ne_one he
  have ha : AnalyticAt ℂ (fun z : ℂ => π * z / 4) w := by fun_prop
  have ht : AnalyticAt ℂ tan (π * w / 4) := by
    rw [show tan = sin / cos from funext tan_eq_sin_div_cos]
    exact analyticAt_sin.div analyticAt_cos hc
  exact ht.comp (f := fun z : ℂ => π * z / 4) ha

theorem stripCoordinate_edge_continuous {w : ℂ} (hw : |w.re| = 1) :
    ContinuousAt stripCoordinate w :=
  (stripCoordinate_edge_analytic hw).continuousAt

theorem strip_radial_margin {z : ℂ} (hz : |z.re| < 1) :
    1 - |z.re| ≤ 2 * ‖cos (π * z / 4)‖ ^ 2 * (1 - ‖stripCoordinate z‖) := by
  have h : 1 - |z.re| ≤ Real.cos (π / 2 * z.re) := by
    have hs := Real.le_sin_mul (sub_nonneg.mpr hz.le) (sub_le_self 1 (abs_nonneg z.re))
    rw [mul_sub, mul_one, Real.sin_pi_div_two_sub,
      ← abs_of_pos Real.pi_div_two_pos, ← abs_mul, Real.cos_abs] at hs
    exact hs
  have hs : ‖sin (π * z / 4)‖ = ‖stripCoordinate z‖ * ‖cos (π * z / 4)‖ := by
    have hc := ((norm_nonneg _).trans_lt (strip_sin_lt_cos hz)).ne'
    rw [stripCoordinate, tan_eq_sin_div_cos, norm_div, div_mul_cancel₀ _ hc]
  rw [← strip_cos_difference, hs] at h
  refine h.trans ?_
  nlinarith [mul_nonneg (sq_nonneg ‖cos (π * z / 4)‖) (sq_nonneg (1 - ‖stripCoordinate z‖))]

theorem strip_cone {w : ℂ} {C : ℝ} (hw : |w.re| = 1) (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, |z.re| < 1 → ‖z - w‖ < r →
      ‖z - w‖ ≤ C * (1 - |z.re|) →
        ‖stripCoordinate z - stripCoordinate w‖ ≤ K * (1 - ‖stripCoordinate z‖) := by
  obtain ⟨L, S, hS, hL⟩ :=
    (stripCoordinate_edge_analytic hw).hasStrictFDerivAt.exists_lipschitzOnWith
  let A : ℂ → ℝ := fun z => 2 * ‖cos (π * z / 4)‖ ^ 2
  have ha : Continuous A := by unfold A; fun_prop
  have hA : ∀ᶠ z in 𝓝 w, A z < A w + 1 :=
    ha.continuousAt.eventually (gt_mem_nhds (by linarith))
  obtain ⟨r, hr, hnear⟩ :=
    Metric.eventually_nhds_iff.mp (hA.and (show ∀ᶠ z in 𝓝 w, z ∈ S from hS))
  have hm : 0 ≤ A w := by unfold A; positivity
  refine ⟨(L : ℝ) * C * (A w + 1), by positivity, r, hr, ?_⟩
  intro z hz hd hg
  have ⟨hb, hs⟩ := hnear (show dist z w < r by rwa [dist_eq_norm])
  have h := hL.dist_le_mul z hs w (mem_of_mem_nhds hS)
  rw [dist_eq_norm, dist_eq_norm] at h
  have hmargin : 1 - |z.re| ≤ (A w + 1) * (1 - ‖stripCoordinate z‖) :=
    (strip_radial_margin hz).trans
      (mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr (stripCoordinate_norm hz).le))
  calc
    _ ≤ (L : ℝ) * (C * (1 - |z.re|)) := h.trans (mul_le_mul_of_nonneg_left hg L.coe_nonneg)
    _ = (L : ℝ) * C * (1 - |z.re|) := (mul_assoc _ _ _).symm
    _ ≤ (L : ℝ) * C * ((A w + 1) * (1 - ‖stripCoordinate z‖)) :=
      mul_le_mul_of_nonneg_left hmargin (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end LieMemory
