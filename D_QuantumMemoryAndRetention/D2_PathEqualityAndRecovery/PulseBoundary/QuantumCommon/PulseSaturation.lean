import QuantumCommon.PulseTransfer
import QuantumCommon.PulseRecoverTensor
import QuantumCommon.PulseRecoverMarginal
import QuantumCommon.PulseRecoverLimit
import QuantumCommon.PulseReturnRigid
import QuantumCommon.PulseWordAxis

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


structure PulseTest (X : ℝ → Matrix ι ι ℂ) (Y : ℝ → Matrix κ κ ℂ)
    (W : ℝ → Matrix τ τ ℂ)
    (ρ : Matrix ι ι ℂ) (ω : Matrix τ τ ℂ) (K : CPTPMap (ι × τ) (κ × τ))
    (Λ : Set ℂ) (T : ℂ → Fin K.krausLen → Matrix (κ × τ) (ι × τ) ℂ) : Prop where
  connected : IsPreconnected Λ
  axis : ∀ t : ℝ, t*Complex.I ∈ Λ
  analytic : ∀ i j k, AnalyticOnNhd ℂ (fun z => T z i j k) Λ
  values : ∀ t : ℝ, ∀ j, T (t*Complex.I) j =
    (Y t ⊗ₖ W t)ᴴ * K.kraus j * (X t ⊗ₖ W t) * CFC.sqrt (ρ ⊗ₖ ω)

def pulseSmall {r : ℕ} (A : ℂ → Fin r → Matrix κ ι ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.re → (pulseInner (A z) (A z)).re ≤ 1

def pulseRight {r : ℕ} (A : ℂ → Fin r → Matrix κ ι ℂ) (Λ : Set ℂ)
    (S : Matrix κ κ ℂ) : Prop :=
  ∃ b : ℕ → ℂ, ∃ U, (∀ᶠ n in atTop, b n ∈ Λ) ∧
    Tendsto (fun n => A (b n)) atTop (𝓝 U) ∧ (∑ j, U j * (U j)ᴴ) ≤ S

set_option maxHeartbeats 2000000 in
theorem pulse_saturated
    (h : PulseTest X Y W ρ ω K Λ T) (hb : pulseSmall T)
    (hp : ρ.PosDef) (ht : trace ρ = 1) (ha : ω.PosDef) (hw : trace ω = 1)
    (hm : pulseMarginal (ρ ⊗ₖ ω) = pulseMarginal (K.apply (ρ ⊗ₖ ω)))
    (hx : X 0 = 1) (hy : Y 0 = 1) (hu : W 0 = 1)
    (dx : HasDerivAt X 0 0) (dy : HasDerivAt Y 0 0)
    (dw : HasDerivAt W D 0) (hd : Dᴴ = -D) :
    ∀ v ∈ Λ, T v = fun j => K.kraus j * CFC.sqrt (ρ ⊗ₖ ω) := by
  have hr := (hp.kronecker ha).posSemidef
  have h₀ : T 0 = fun j => K.kraus j * CFC.sqrt (ρ ⊗ₖ ω) := by
    funext j
    simpa [hx,hy,hu] using h.values 0 j
  have hv := pulse_recover_inner K hr
  rw [trace_kronecker,ht,hw,one_mul] at hv
  refine pulse_rigid h.connected (by simpa using h.axis 0) h.analytic h₀ hv hb ?_
    (pulse_recover_aux K hr hm D)
  intro i
  simp_rw [h.values]
  exact pulse_word_axis hx hy hu dx dy dw hd _ _

theorem pulse_data (h : PulseTest X Y W ρ ω K Λ T)
    (hs : ∀ v ∈ Λ, T v = fun j => K.kraus j * CFC.sqrt (ρ ⊗ₖ ω))
    (hp : ρ.PosDef) (ha : ω.PosDef)
    (hy : ∀ t, Y t ∈ unitaryGroup κ ℂ) (hu : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (ht : trace ρ = trace σ) (hr : pulseRight T Λ (σ ⊗ₖ ω)) :
    K.apply (ρ ⊗ₖ ω) = σ ⊗ₖ ω ∧
    ∀ j t, K.kraus j * (X t ⊗ₖ W t) = (Y t ⊗ₖ W t) * K.kraus j := by
  obtain ⟨b,U,hb,hl,hU⟩ := hr
  refine ⟨pulse_recover_limit K (hp.kronecker ha).posSemidef
    (by rw [trace_kronecker,trace_kronecker,ht]) hs hb hl hU,?_⟩
  have hi := pulse_recover_tensor K hp ha (X:=X) hy hu (fun t j => by
    rw [← h.values,hs _ (h.axis t)])
  exact fun j t => hi t j

end QuantumCommon
