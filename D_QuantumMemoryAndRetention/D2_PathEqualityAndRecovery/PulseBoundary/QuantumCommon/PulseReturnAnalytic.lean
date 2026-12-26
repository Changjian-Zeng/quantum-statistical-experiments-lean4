import QuantumCommon.PulseReturnCore

noncomputable section
namespace QuantumCommon
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Project off the whole fixed intersection before extracting the first
    nonzero Taylor order. This removes every lower order at the same time. -/
theorem pulse_decouple {S : ℝ → Submodule ℝ E} (hS : pulseRecurrent S)
    {B F : ℝ → E} {q : ℝ → ℝ}
    (hB : AnalyticOnNhd ℝ B Set.univ) (hF : AnalyticAt ℝ F 0)
    (hq : Tendsto q atTop (𝓝[≠] 0)) (he : ∀ᶠ t in atTop, B t = F (q t))
    (hm : ∀ᶠ t in atTop, B t ∈ S t) : ∀ s t, B t ∈ S s := by
  let K := ⨅ s, S s
  obtain ⟨M,hM⟩ := K.exists_isCompl
  let P := LinearMap.toContinuousLinearMap (M.projection K hM.symm)
  have hPF : AnalyticAt ℝ (P ∘ F) 0 := (P.analyticAt _).comp hF
  have hmem : ∀ᶠ t in atTop, (P ∘ F) (q t) ∈ S t ⊓ M := by
    filter_upwards [he,hm] with t ht hs
    rw [Function.comp_apply,← ht]
    have hk : B t - P (B t) ∈ K := Submodule.sub_projection_mem hM.symm _
    have hs' : B t - P (B t) ∈ S t := (iInf_le S t) hk
    refine ⟨?_,?_⟩
    · change P (B t) ∈ S t
      simpa only [sub_sub_cancel] using (S t).sub_mem hs hs'
    · rw [← Submodule.range_projection hM.symm]
      exact ⟨B t,rfl⟩
  have hz := pulse_leading hS M hM.symm.disjoint hPF hq hmem
  have hq' := hq.mono_right nhdsWithin_le_nhds
  have heq : ∀ᶠ t in atTop, (P ∘ B) t = 0 := by
    filter_upwards [he,hq'.eventually hz] with t ht he'
    exact (congrArg P ht).trans he'
  obtain ⟨T,hT⟩ := eventually_atTop.1 heq
  have hloc : P ∘ B =ᶠ[𝓝 (T+1)] (fun _ => (0:E)) := by
    filter_upwards [lt_mem_nhds (lt_add_one T)] with t ht
    exact hT t ht.le
  have han : AnalyticOnNhd ℝ (P ∘ B) Set.univ :=
    fun t ht => (P.analyticAt _).comp (hB t ht)
  have hzero := han.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hloc
  intro s t
  have hk : B t ∈ K := by
    rw [← Submodule.ker_projection hM.symm]
    exact LinearMap.mem_ker.mpr (congrFun hzero t)
  exact (iInf_le S s) hk

end QuantumCommon
