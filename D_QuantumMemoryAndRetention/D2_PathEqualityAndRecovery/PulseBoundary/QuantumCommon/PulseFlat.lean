import QuantumCommon.PulseSaturation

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
theorem pulse_flat
    (h : PulseTest X Y W ρ ω K Λ T) (hb : pulseSmall T)
    (hp : ρ.PosDef) (ht : trace ρ = 1) (ha : ω.PosDef) (hw : trace ω = 1)
    (hx : X 0 = 1) (hy : Y 0 = 1) (hu : W 0 = 1)
    (dx : HasDerivAt X 0 0) (dy : HasDerivAt Y 0 0)
    (dw : HasDerivAt W 0 0) :
    ∀ v ∈ Λ, T v = fun j => K.kraus j * CFC.sqrt (ρ ⊗ₖ ω) := by
  have hr := (hp.kronecker ha).posSemidef
  have h₀ : T 0 = fun j => K.kraus j * CFC.sqrt (ρ ⊗ₖ ω) := by
    funext j
    simpa [hx,hy,hu] using h.values 0 j
  have hv := pulse_recover_inner K hr
  rw [trace_kronecker,ht,hw,one_mul] at hv
  have hzero : pulseInner (fun j => K.kraus j * CFC.sqrt (ρ ⊗ₖ ω))
      (fun j => (K.kraus j * ((1 : Matrix ι ι ℂ) ⊗ₖ (0 : Matrix τ τ ℂ)) -
        ((1 : Matrix κ κ ℂ) ⊗ₖ (0 : Matrix τ τ ℂ)) * K.kraus j) * CFC.sqrt (ρ ⊗ₖ ω)) = 0 := by
    apply pulse_recover_diff K hr
    simp
  refine pulse_rigid h.connected (by simpa using h.axis 0) h.analytic h₀ hv hb ?_
    hzero
  intro i
  simp_rw [h.values]
  exact pulse_word_axis hx hy hu dx dy dw (by simp) _ _


end QuantumCommon
