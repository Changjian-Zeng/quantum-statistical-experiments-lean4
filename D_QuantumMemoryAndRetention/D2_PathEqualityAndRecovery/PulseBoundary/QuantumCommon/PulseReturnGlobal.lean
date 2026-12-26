import QuantumCommon.PulseReturnSquare

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

theorem pulse_global {Ω : Set ℂ} (ho : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {F : ℂ → Fin r → Matrix κ ι ℂ} {V : Fin r → Matrix κ ι ℂ}
    (ha : ∀ i j k, AnalyticOnNhd ℂ (fun z => F z i j k) Ω)
    (hv : (pulseInner V V).re = 1)
    (hb : ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.re → (pulseInner (F z) (F z)).re ≤ 1)
    (hp : ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.re → (pulseInner V (F z)).re = 1) :
    ∀ z ∈ Ω, F z = V := by
  have ht : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht' : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t h
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from h))
  have hf : ∃ᶠ z in 𝓝[≠] (0:ℂ), F z = V := by
    apply ht'.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually hb,ht.eventually hp,self_mem_nhdsWithin] with t h₁ h₂ h
    have hp' : 0 < (t:ℂ).re := h
    exact pulse_inner_eq _ _ hv (h₁ hp') (h₂ hp')
  intro z h
  funext i
  ext j k : 1
  have hV : AnalyticOnNhd ℂ (fun _ => V i j k) Ω := fun _ _ => analyticAt_const
  apply (ha i j k).eqOn_of_preconnected_of_frequently_eq hV ho hz _ h
  exact hf.mono fun _ he => congrArg (fun M => M i j k) he

end QuantumCommon
