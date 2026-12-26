import QuantumCommon.PulseBounded
import QuantumCommon.PulseRate
import QuantumCommon.PulseRecoverApproach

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


theorem pulse_closed_right {S : Matrix (κ × τ) (κ × τ) ℂ}
    (hcl : PulseClosed K Λ T S) : pulseRight T Λ S := by
  obtain ⟨b,hb,hl⟩ := pulse_recover_approach hcl.interior hcl.continuous
  refine ⟨b,T 1,hb,hl,?_⟩
  obtain ⟨L,U,E,M,hu,hb,he,hT⟩ := hcl.edge 1 rfl
  rw [hT]
  exact pulse_recover_edge K hu hb he

set_option maxHeartbeats 1600000 in
theorem pulse_closed_recovery [Nonempty ι] [Nonempty κ]
    (h : PulseStrip H L Ω F X Y)
    (hp : pulsePresented Ω H F P Q)
    (dF : HasDerivAt F ((2:ℂ)⁻¹ • (L-H)) 0)
    (hu : ∀ t : ℝ, star (F (t*Complex.I)) * F (t*Complex.I) = 1)
    (hw : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (hw₀ : W 0 = 1) (dw : HasDerivAt W D 0)
    (ha : ω.PosDef) (hω : trace ω = 1)
    (hm : pulseMarginal (K.apply (pulseState L.1 ⊗ₖ ω)) = ω)
    (hT : PulseTest X Y W (pulseState L.1) ω K Λ T)
    (hcl : PulseClosed K Λ T (pulseState L.2 ⊗ₖ ω))
    (heq : pulseRate L.1 = pulseRate L.2) :
    ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι,
      ∀ i, Φ.apply (P i) = Q i ∧ Ψ.apply (Q i) = P i := by
  obtain ⟨hr,ht,_⟩ := pulse_normalized (H:=L.1) (congrArg Prod.fst h.right)
  obtain ⟨_,hs,_⟩ := pulse_normalized (H:=L.2) (congrArg Prod.snd h.right)
  obtain ⟨hx,hy⟩ := pulse_strip_unitary h hu
  have hb := pulse_closed_small hT hcl hx hy hw hr ha ht hs hω
  exact pulse_rate_recovery h hp dF hu hw hw₀ dw ha hω hm hT hb
    (pulse_closed_right hcl) heq

end QuantumCommon
