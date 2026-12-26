import QuantumCommon.PulseSufficient
import QuantumCommon.PulseWordFinal

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {H L : PulseSpace ι κ} {Ω : Set ℂ} {F : ℂ → PulseSpace ι κ}
  {X : ℝ → Matrix ι ι ℂ} {Y : ℝ → Matrix κ κ ℂ}


variable {I τ : Type} [Fintype τ] [DecidableEq τ]
    {P : I → Matrix ι ι ℂ} {Q : I → Matrix κ κ ℂ}
    {z : ℂ} {W : ℝ → Matrix τ τ ℂ} {ω : Matrix τ τ ℂ}
    {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


theorem pulse_transfer (h : PulseStrip H L Ω F X Y)
    (hp : pulsePresented Ω H F P Q) (hz : z ≠ 0)
    (hρ : ρ = z • (exp L).1) (hσ : σ = z • (exp L).2)
    (hx : ∀ t, X t ∈ unitaryGroup ι ℂ) (hy : ∀ t, Y t ∈ unitaryGroup κ ℂ)
    (hw : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (ax : ∀ i j, AnalyticOnNhd ℝ (fun t => X t i j) Set.univ)
    (ay : ∀ i j, AnalyticOnNhd ℝ (fun t => Y t i j) Set.univ)
    (cw : ∀ i j, ContinuousAt (fun t => W t i j) 0) (hw₀ : W 0 = 1)
    (hω : trace ω = 1)
    (K : CPTPMap (ι × τ) (κ × τ)) (hstate : K.apply (ρ ⊗ₖ ω) = σ ⊗ₖ ω)
    (hint : ∀ j t, K.kraus j * (X t ⊗ₖ W t) = (Y t ⊗ₖ W t) * K.kraus j) :
    ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i := by
  apply pulse_sufficient h hp hz
  rw [← hρ,← hσ]
  exact pulse_word_eq hx hy hw ax ay cw hw₀ hω K hstate hint

end QuantumCommon
