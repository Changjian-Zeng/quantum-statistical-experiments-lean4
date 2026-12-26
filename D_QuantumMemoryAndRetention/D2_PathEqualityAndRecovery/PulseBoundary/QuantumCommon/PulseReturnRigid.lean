import QuantumCommon.PulseReturnGlobal
import QuantumCommon.PulseReturnTangent
import QuantumCommon.PulseWordScalar

noncomputable section
namespace QuantumCommon
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {ι κ : Type} [Fintype ι] [Fintype κ] {r : ℕ}

theorem pulse_rigid {Ω : Set ℂ} (ho : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {F : ℂ → Fin r → Matrix κ ι ℂ} {V Z : Fin r → Matrix κ ι ℂ}
    (ha : ∀ i j k, AnalyticOnNhd ℂ (fun z => F z i j k) Ω)
    (h₀ : F 0 = V) (hv : pulseInner V V = 1)
    (hb : ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.re → (pulseInner (F z) (F z)).re ≤ 1)
    (ht : ∀ i, HasDerivAt (fun t:ℝ => F ((t:ℂ)*Complex.I) i) (Z i) 0)
    (hd : pulseInner V Z = 0) : ∀ z ∈ Ω, F z = V := by
  have hv' : (pulseInner V V).re = 1 := by rw [hv,Complex.one_re]
  have hp := pulse_inner_analytic (F:=F) V (fun i j k => ha i j k 0 hz)
  have he := pulse_scalar hp
    (hb.mono fun z h x => pulse_inner_le V (F z) hv' (h x))
    (by rw [h₀,hv]) (by rw [pulse_inner_tangent hp ht hd,Complex.zero_re])
  apply pulse_global ho hz ha hv' hb
  filter_upwards [he] with z h _
  exact congrArg Complex.re h

end QuantumCommon
