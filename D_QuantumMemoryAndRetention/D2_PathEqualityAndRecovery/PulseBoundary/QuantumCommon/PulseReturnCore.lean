import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

noncomputable section
namespace QuantumCommon
open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- All convergent selections at late times have a limit in each section. -/
def pulseRecurrent (S : ℝ → Submodule ℝ E) : Prop :=
  ∀ g : ℝ → E, ∀ a : E, Tendsto g atTop (𝓝 a) → (∀ᶠ t in atTop, g t ∈ S t) →
    ∀ s : ℝ, a ∈ S s

theorem pulse_leading {S : ℝ → Submodule ℝ E} (hS : pulseRecurrent S)
    (M : Submodule ℝ E) (hM : Disjoint M (⨅ s, S s))
    {F : ℝ → E} (hF : AnalyticAt ℝ F 0)
    {q : ℝ → ℝ} (hq : Tendsto q atTop (𝓝[≠] 0))
    (hm : ∀ᶠ t in atTop, F (q t) ∈ S t ⊓ M) :
    ∀ᶠ x in 𝓝 (0:ℝ), F x = 0 := by
  by_contra h
  obtain ⟨j,G,hG,hne,he⟩ := hF.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h
  have hq' := hq.mono_right nhdsWithin_le_nhds
  have hl : Tendsto (fun t => G (q t)) atTop (𝓝 (G 0)) := hG.continuousAt.tendsto.comp hq'
  have hgm : ∀ᶠ t in atTop, G (q t) ∈ S t ⊓ M := by
    filter_upwards [hm,hq'.eventually he,hq.eventually self_mem_nhdsWithin] with t ht he' ht'
    have hn : q t ≠ 0 := ht'
    rw [he',sub_zero] at ht
    simpa only [inv_smul_smul₀ (pow_ne_zero j hn)] using
      (S t ⊓ M).smul_mem ((q t)^j)⁻¹ ht
  have hs : G 0 ∈ ⨅ s, S s := by
    simpa only [Submodule.mem_iInf] using hS _ _ hl (hgm.mono fun _ ht => ht.1)
  have hmem : G 0 ∈ M :=
    M.isClosed_of_finiteDimensional.mem_of_tendsto hl (hgm.mono fun _ ht => ht.2)
  exact hne (Submodule.disjoint_def.mp hM _ hmem hs)

end QuantumCommon
