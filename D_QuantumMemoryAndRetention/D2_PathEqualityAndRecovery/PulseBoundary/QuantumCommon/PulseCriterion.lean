import QuantumCommon.PulseSaturation
import QuantumCommon.PulseReturnUnitary
import QuantumCommon.PulseReturnRegular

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


variable {K : CPTPMap (ι × τ) (κ × τ)} {D : Matrix τ τ ℂ}
  {T : ℂ → Fin K.krausLen → Matrix (κ × τ) (ι × τ) ℂ}
  {Λ : Set ℂ}


set_option maxHeartbeats 2000000 in
theorem pulse_criterion (h : PulseStrip H L Ω F X Y)
    (hp : pulsePresented Ω H F P Q)
    (dF : HasDerivAt F ((2:ℂ)⁻¹ • (L-H)) 0)
    (hu : ∀ t : ℝ, star (F (t*Complex.I)) * F (t*Complex.I) = 1)
    (hw : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (hw₀ : W 0 = 1) (dw : HasDerivAt W D 0)
    (ha : ω.PosDef) (hω : trace ω = 1)
    (hz : z ≠ 0) (hρ : ρ = z • (exp L).1) (hσ : σ = z • (exp L).2)
    (hr : ρ.PosDef) (ht : trace ρ = 1) (hs : trace σ = 1)
    (hm : pulseMarginal (K.apply (ρ ⊗ₖ ω)) = ω)
    (hT : PulseTest X Y W ρ ω K Λ T)
    (hb : pulseSmall T) (he : pulseRight T Λ (σ ⊗ₖ ω)) :
    ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i := by
  obtain ⟨hx,hy,dx,dy,ax,ay⟩ := pulse_strip_regular h dF
  obtain ⟨ux,uy⟩ := pulse_strip_unitary h hu
  obtain ⟨hd,cw⟩ := pulse_aux_regular hw₀ hw dw
  have hm' : pulseMarginal (ρ ⊗ₖ ω) = pulseMarginal (K.apply (ρ ⊗ₖ ω)) := by
    rw [pulse_marginal_tensor,ht,one_smul,hm]
  have hv := pulse_saturated hT hb hr ht ha hω hm' hx hy hw₀ dx dy dw hd
  obtain ⟨hs',hi⟩ := pulse_data hT hv hr ha uy hw (ht.trans hs.symm) he
  exact pulse_transfer h hp hz hρ hσ ux uy hw ax ay cw hw₀ hω K hs' hi

end QuantumCommon
