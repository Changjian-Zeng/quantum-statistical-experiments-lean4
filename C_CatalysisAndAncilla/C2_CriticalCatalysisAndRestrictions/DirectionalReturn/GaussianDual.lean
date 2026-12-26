import GaussianThreshold

noncomputable section
namespace GaussianRange
open Real Set Filter Topology MeasureTheory AuxiliaryRadius
set_option maxHeartbeats 2000000

variable {u v A B r : ℝ}

theorem functional_nonpos {X : Type} [TopologicalSpace X] [CompactSpace X]
    {L : C(X,ℝ) →L[ℝ] ℝ} (hL : ∀ f, StrictNegative f → L f < 0)
    {g : C(X,ℝ)} (h : ∀ x, g x ≤ 0) : L g ≤ 0 := by
  have u : Continuous (fun a : ℝ => L (g - a • (1 : C(X,ℝ)))) := by fun_prop
  have t := (u.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  simp only [zero_smul,sub_zero] at t
  apply le_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with a ha
  apply le_of_lt
  apply hL
  intro x
  simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.one_apply,
    mul_one,sub_neg]
  exact (h x).trans_lt ha

theorem transfer (hu : 0 < u) (hv : u < v) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ y ∂μ, |y| ≤ A) (cmp : ∀ x, blend μ u x ≤ exp B * blend μ v x)
    {L : C(Band r,ℝ) →L[ℝ] ℝ} (hL : ∀ f, StrictNegative f → L f < 0)
    (t : ℝ) :
    Integrable (fun y => L (graph r u v B (y+t))) μ ∧
    (∫ y, L (graph r u v B (y+t)) ∂μ) ≤ 0 := by
  let f := fun y => graph r u v B (y+t)
  have cf : Continuous f := (continuous_iff_continuousAt.mpr
    (fun z => (graph_analytic r u v B z).continuousAt)).comp (continuous_id.add continuous_const)
  have hf : Integrable f μ := by
    obtain ⟨c,hc⟩ := (isCompact_Icc (a:=-A) (b:=A)).exists_bound_of_continuousOn cf.continuousOn
    exact (integrable_const c).mono' cf.aestronglyMeasurable
      (hs.mono fun y hy => hc y (abs_le.mp hy))
  refine ⟨L.integrable_comp hf,?_⟩
  change (∫ y, L (f y) ∂μ) ≤ 0
  rw [L.integral_comp_comm hf]
  apply functional_nonpos hL
  intro x
  change (ContinuousMap.evalCLM ℝ x) (∫ y, f y ∂μ) ≤ 0
  rw [← (ContinuousMap.evalCLM ℝ x).integral_comp_comm hf]
  change (∫ y, kernel u v B ((x:ℝ)-(y+t)) ∂μ) ≤ 0
  simp_rw [show ∀ y : ℝ, (x:ℝ)-(y+t)=(x:ℝ)-t-y by intro;ring]
  change (∫ y, curve u ((x:ℝ)-t-y)-exp B * curve v ((x:ℝ)-t-y) ∂μ) ≤ 0
  rw [integral_sub (curve_integrable hu _ _) ((curve_integrable (hu.trans hv) _ _).const_mul _),
    integral_const_mul,sub_nonpos]
  exact cmp _

theorem optimal (hu : 0 < u) (hv : u < v) (ha : 0 ≤ A)
    (q : Admits u v A (exp B)) : optimum u v B ≤ A := by
  by_contra! bad
  obtain ⟨s,hs,lt⟩ := exists_between bad
  obtain ⟨r,hr⟩ := split_radius hu hv B (ha.trans hs.le) lt
  obtain ⟨L,S,_,hL,pos⟩ := shifted hu hv ha hs hr
  obtain ⟨μ,hμ,hb,cmp⟩ := q
  let f := fun y => ∑ t ∈ S, L (graph r u v B (y+t))
  have fi : Integrable f μ := integrable_finsetSum S (fun t _ => (transfer hu hv hb cmp hL t).1)
  have hp : 0 < ∫ y, f y ∂μ := by
    have h : ∀ᵐ y ∂μ, 0 < f y := hb.mono fun y hy => pos ⟨y,abs_le.mp hy⟩
    by_contra! bad
    have zero := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ e => e.le) fi).mp
      (le_antisymm bad (integral_nonneg_of_ae (h.mono fun _ e => e.le)))
    obtain ⟨y,p,b⟩ := (h.and zero).exists
    exact p.ne' b
  unfold f at hp
  rw [integral_finsetSum _ (fun t _ => (transfer hu hv hb cmp hL t).1)] at hp
  exact hp.not_ge (Finset.sum_nonpos fun t _ => (transfer hu hv hb cmp hL t).2)
end GaussianRange