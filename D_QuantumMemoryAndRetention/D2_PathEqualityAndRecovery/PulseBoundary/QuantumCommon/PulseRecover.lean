import QuantumCommon.PulseRecoverSwap
import QuantumCommon.PulseRecoverChannel
import QuantumCommon.PulseWordNegative

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (G : StarSubalgebra ℂ (Matrix ι ι ℂ × Matrix κ κ ℂ))
  {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}


theorem pulse_recover (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (he : ∀ V ∈ G, trace (ρ*V.1) = trace (σ*V.2))
    (hs : ∀ V ∈ G, σ * V.2 = V.2 * σ) :
    ∃ Φ : CPTPMap ι κ, Φ.krausLen = Fintype.card (ι × κ) ∧
      ∀ V ∈ G, Φ.apply (ρ*V.1) = σ*V.2 := by
  obtain ⟨T,hm,ht⟩ := pulse_recover_map G hρ hσ he
  have hc : (choiOnPairs T).PosSemidef := by
    apply pulse_psd (pulse_recover_hermitian G hσ hs hm ht)
      (Matrix.PosDef.one.kronecker hσ) (pulseLift G)
    · exact fun i j => hm (single i j 1)
    · exact pulse_recover_test G T ht
  obtain ⟨Φ,hl,hΦ⟩ := pulse_recover_channel G hσ hs hm ht hc
  refine ⟨Φ,hl,?_⟩
  intro V hv
  rw [hΦ,pulse_recover_rows G hσ he hm ht V hv,hs V hv]

theorem pulse_recover_both (hρ : ρ.PosDef) (hσ : σ.PosDef)
    (he : ∀ V ∈ G, trace (ρ*V.1) = trace (σ*V.2))
    (hr : ∀ V ∈ G, ρ * V.1 = V.1 * ρ)
    (hs : ∀ V ∈ G, σ * V.2 = V.2 * σ) :
    ∃ Φ : CPTPMap ι κ, ∃ Ψ : CPTPMap κ ι, ∀ V ∈ G,
      Φ.apply (ρ*V.1) = σ*V.2 ∧ Ψ.apply (σ*V.2) = ρ*V.1 := by
  obtain ⟨Φ,_,hf⟩ := pulse_recover G hρ hσ he hs
  obtain ⟨Ψ,_,hb⟩ := pulse_recover (pulseSwap G) hσ hρ
    (fun V hv => (he V.swap hv).symm) (fun V hv => hr V.swap hv)
  exact ⟨Φ,Ψ,fun V hv => ⟨hf V hv,hb V.swap hv⟩⟩

end QuantumCommon
