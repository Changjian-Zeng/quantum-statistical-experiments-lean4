import GaussianValue

noncomputable section
namespace GaussianRange
open Real Set Filter Topology MeasureTheory AuxiliaryRadius
set_option maxHeartbeats 1800000

variable {u v A B c : ℝ}

theorem interior (hu : 0 < u) (hv : u < v) (ha : 0 < A)
    (q : Admits u v A c) (lt : c < exp B) : optimum u v B < A := by
  apply radius_strict hu hv ha
  obtain ⟨r,hr⟩ := from_band hu hv B ha.le
  apply hr
  by_contra bad
  have : Nonempty (Band A) := ⟨⟨0,neg_nonpos.mpr ha.le,ha.le⟩⟩
  obtain ⟨L,hL,h⟩ := separation _ bad
  obtain ⟨μ,hμ,hs,cmp⟩ := q
  let f := graph r u v B
  have cf : Continuous f := continuous_iff_continuousAt.mpr
    (fun z => (graph_analytic r u v B z).continuousAt)
  have hf : Integrable f μ := by
    obtain ⟨d,hd⟩ := (isCompact_Icc (a:=-A) (b:=A)).exists_bound_of_continuousOn cf.continuousOn
    exact (integrable_const d).mono' cf.aestronglyMeasurable
      (hs.mono fun y hy => hd y (abs_le.mp hy))
  have g : StrictNegative (∫ y, f y ∂μ) := by
    intro x
    change (ContinuousMap.evalCLM ℝ x) (∫ y, f y ∂μ) < 0
    rw [← (ContinuousMap.evalCLM ℝ x).integral_comp_comm hf]
    change (∫ y, curve u ((x:ℝ)-y)-exp B*curve v ((x:ℝ)-y) ∂μ) < 0
    rw [integral_sub (curve_integrable hu _ _) ((curve_integrable (hu.trans hv) _ _).const_mul _),
      integral_const_mul,sub_neg]
    apply (cmp x).trans_lt
    apply mul_lt_mul_of_pos_right lt
    change 0 < blend μ v x
    rw [blend,show (fun t => curve v ((x:ℝ)-t)) =
      (fun t => exp (-(log v)/2-((x:ℝ)-t)^2/(2*v))) from rfl,
      integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
      (curve_integrable (hu.trans hv) μ x)]
    simp [Function.support,exp_ne_zero]
  apply (hL _ g).not_ge
  rw [← L.integral_comp_comm hf]
  exact integral_nonneg_of_ae (hs.mono fun y hy => h ⟨y,abs_le.mp hy⟩)

theorem critical (hu : 0 < u) (hv : u < v) (hB : 0 < B)
    (lt : B < log (√(v/u))) :
    IsLeast {c : ℝ | Admits u v (optimum u v B) c} (exp B) := by
  refine ⟨realized hu hv hB,?_⟩
  intro c hc
  by_contra! bad
  exact (lt_irrefl _) (interior hu hv (positive hu hv hB lt) hc bad)

theorem unique_radius (hu : 0 < u) (hv : u < v) (hB : 0 < B)
    (lt : B < log (√(v/u))) :
    ∃! A : ℝ, 0 ≤ A ∧ IsLeast {c : ℝ | Admits u v A c} (exp B) := by
  refine ⟨_,⟨optimum_nonneg hu hv hB,critical hu hv hB lt⟩,?_⟩
  rintro A ⟨ha,h⟩
  apply le_antisymm _ (optimal hu hv ha h.1)
  by_contra! bad
  obtain ⟨b,_,hb,q⟩ := high_radius hu hv hB bad
  exact (exp_lt_exp.mpr hb).not_ge (h.2 q)

end GaussianRange
