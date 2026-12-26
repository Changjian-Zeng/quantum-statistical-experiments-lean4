import QuantumCommon.PulseJoint

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E] [FiniteDimensional ℂ E]
  (G : StarSubalgebra ℂ E)


theorem pulse_axis_frequent {P : ℂ → Prop} (hp : ∀ t : ℝ, P (t*Complex.I)) :
    ∃ᶠ z in 𝓝[≠] (0:ℂ), P z := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)*Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh : Continuous (fun t : ℝ => (t:ℂ)*Complex.I) := by fun_prop
      simpa using (hh.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  exact ht.frequently (Frequently.of_forall hp)

theorem pulse_continue {Ω : Set ℂ} (ho : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {F : ℂ → E} (hf : AnalyticOnNhd ℂ F Ω)
    (ha : ∀ t : ℝ, F (t*Complex.I) ∈ G) :
    ∀ z ∈ Ω, F z ∈ G := by
  let S := G.toSubalgebra.toSubmodule
  have hc : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  let L : E →L[ℂ] (E ⧸ S) := ⟨S.mkQ,S.continuous_mkQ⟩
  have hz' (v : E) : L v = 0 ↔ v ∈ G := Submodule.Quotient.mk_eq_zero S
  have hl : AnalyticOnNhd ℂ (fun z => L (F z)) Ω :=
    fun z h => (L.analyticAt (F z)).comp (hf z h)
  have h₀ : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : E ⧸ S)) Ω :=
    fun _ _ => analyticAt_const
  have hh := hl.eqOn_of_preconnected_of_frequently_eq h₀ ho hz
    (pulse_axis_frequent (fun t => (hz' _).mpr (ha t)))
  exact fun z h => (hz' _).mp (hh h)

end QuantumCommon
