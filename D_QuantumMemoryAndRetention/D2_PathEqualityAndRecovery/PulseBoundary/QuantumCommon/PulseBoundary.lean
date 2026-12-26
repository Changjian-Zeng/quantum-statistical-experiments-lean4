import QuantumCommon.PulseLog
import QuantumCommon.PulseContinue

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E] [FiniteDimensional ℂ E]
  (G : StarSubalgebra ℂ E)


def pulseEdge (Ω : Set ℂ) (F : ℂ → E) (U : ℝ → E) (D : E) : Prop :=
  ∃ (u r : ℝ) (R : E) (z : ℕ → ℂ), 0 < r ∧
    (∀ᶠ k in atTop, z k ∈ Ω) ∧ Tendsto (fun k => F (z k)) atTop (𝓝 R) ∧
    R * star R = star (U u) * exp (r • D) * U u

theorem pulse_boundary {Ω : Set ℂ} {F : ℂ → E} {U : ℝ → E}
    (ho : IsPreconnected Ω) (hz : 0 ∈ Ω) (hF : AnalyticOnNhd ℂ F Ω)
    (hU : ∀ s, star (U s) * U s = 1)
    (hu : ∀ s, U s * star (U s) = 1)
    (h : ∀ s t, U s * F ((t:ℝ)*Complex.I) * star (U s) ∈ G)
    {D : E} (hd : IsSelfAdjoint D) (he : pulseEdge Ω F U D) :
    D ∈ G := by
  obtain ⟨u,r,R,z,hr,hm,hl,hh⟩ := he
  have ha : AnalyticOnNhd ℂ (fun a => U u * F a * star (U u)) Ω :=
    fun a h₀ => (analyticAt_const.mul (hF a h₀)).mul analyticAt_const
  have hb := pulse_continue G ho hz ha (h u)
  have hc : U u * R * star (U u) ∈ G :=
    (pulse_closed G).mem_of_tendsto ((tendsto_const_nhds.mul hl).mul tendsto_const_nhds)
      (hm.mono fun k hk => hb _ hk)
  have hs : star (U u * R * star (U u)) ∈ G := star_mem hc
  have hp := mul_mem hc hs
  have hu' := hU u
  rw [star_mul,star_star,star_mul,← mul_assoc, mul_assoc _ (star (U u)) (U u),
      hu',mul_one,← mul_assoc,mul_assoc (U u) R,hh,← mul_assoc,← mul_assoc,
      hu,one_mul,mul_assoc,hu,mul_one] at hp
  exact pulse_log G hd hr hp

end QuantumCommon
