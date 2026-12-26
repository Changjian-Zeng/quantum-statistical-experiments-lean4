import QuantumCommon.PulseWordTrace
import QuantumCommon.PulseWordContinuous

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]

theorem pulse_word_eq
    {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ} {W : ℝ → Matrix τ τ ℂ}
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ} {ω : Matrix τ τ ℂ}
    (hx : ∀ t, X t ∈ unitaryGroup ι ℂ) (hy : ∀ t, Y t ∈ unitaryGroup κ ℂ)
    (hw : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (ax : ∀ i j, AnalyticOnNhd ℝ (fun t => X t i j) Set.univ)
    (ay : ∀ i j, AnalyticOnNhd ℝ (fun t => Y t i j) Set.univ)
    (cw : ∀ i j, ContinuousAt (fun t => W t i j) 0) (hw₀ : W 0 = 1)
    (hω : trace ω = 1)
    (K : CPTPMap (ι × τ) (κ × τ)) (hstate : K.apply (ρ ⊗ₖ ω) = σ ⊗ₖ ω)
    (hint : ∀ j t, K.kraus j * (X t ⊗ₖ W t) = (Y t ⊗ₖ W t) * K.kraus j)
    (w : List (ℝ × Bool)) :
    trace (ρ * pulseWord X w) = trace (σ * pulseWord Y w) := by
  have he := (pulse_word_analytic ax ρ w).eqOn_of_preconnected_of_eventuallyEq
    (pulse_word_analytic ay σ w) isPreconnected_univ (Set.mem_univ (0:ℝ))
    ((pulse_word_near cw hw₀ hω w).mono fun a ha =>
      mul_right_cancel₀ ha (pulse_word_product hx hy hw K hstate hint (pulseScale w a)))
    (Set.mem_univ (1:ℝ))
  have hid : pulseScale w 1 = w := by simp [pulseScale]
  simpa only [hid] using he

end QuantumCommon
