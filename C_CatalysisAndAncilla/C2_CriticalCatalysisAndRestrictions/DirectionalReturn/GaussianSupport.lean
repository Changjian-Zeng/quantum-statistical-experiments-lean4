import GaussianRoot

noncomputable section
namespace GaussianRange
open Real Set Filter Topology MeasureTheory AuxiliaryRadius
set_option maxHeartbeats 1800000

variable {u v A B : ℝ}

theorem common_support (hu : 0 < u) (hv : u < v) (ha : 0 < optimum u v B) :
    ∃ S : Set ℝ, S.Finite ∧ S ⊆ Icc (-(optimum u v B)) (optimum u v B) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ y ∂μ, |y| ≤ optimum u v B) →
        (∀ x, blend μ u x ≤ exp B * blend μ v x) → ∀ᵐ y ∂μ, y ∈ S := by
  let A := optimum u v B
  have : Nonempty (Band A) := ⟨⟨0,neg_nonpos.mpr ha.le,ha.le⟩⟩
  obtain ⟨r,hr⟩ := from_band hu hv B ha.le
  have bad : ¬ Uniform r u v B A := fun h => (lt_irrefl A) (radius_strict hu hv ha (hr h))
  obtain ⟨L,hL,h⟩ := separation _ bad
  let f : ℝ → ℝ := fun y => L (graph r u v B y)
  have hf : AnalyticOnNhd ℝ f univ := fun x _ =>
    (L.analyticAt _).comp (graph_analytic _ _ _ _ _)
  obtain ⟨R,_,he⟩ := ends hu hv B
  have b : f (r+R) < 0 := hL _ fun x =>
    he _ (by linarith [x.property.2,neg_le_abs ((x:ℝ)-(r+R))])
  have nz := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left (fun e => b.ne (e (mem_univ _)))
  have m : {x | f x ≠ 0} ∈ codiscreteWithin (Icc (-A) A) :=
    Filter.codiscreteWithin_mono (subset_univ _) nz
  refine ⟨_,isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin m,sdiff_subset,?_⟩
  intro μ hμ hs cmp
  have t : Integrable f μ ∧ (∫ y, f y ∂μ) ≤ 0 := by
    simpa only [f,add_zero] using transfer hu hv hs cmp hL 0
  have p : ∀ᵐ y ∂μ, 0 ≤ f y := hs.mono fun y hy => h ⟨y,abs_le.mp hy⟩
  have z := (integral_eq_zero_iff_of_nonneg_ae p t.1).mp
    (le_antisymm t.2 (integral_nonneg_of_ae p))
  filter_upwards [hs,z] with y hy e
  exact ⟨abs_le.mp hy,fun d => d e⟩

theorem ratio_form (hu : 0 < u) (hv : u < v) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (c : ℝ) : (∀ x, blend μ u x ≤ c * blend μ v x) ↔
      ∀ x, blend μ u x / blend μ v x ≤ c := by
  apply forall_congr'
  intro x
  apply (div_le_iff₀ _).symm
  rw [blend,show (fun t => curve v (x-t)) = (fun t => exp (-(log v)/2-(x-t)^2/(2*v))) from rfl,
    integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
    (curve_integrable (hu.trans hv) μ x)]
  simp [Function.support,exp_ne_zero]

end GaussianRange
