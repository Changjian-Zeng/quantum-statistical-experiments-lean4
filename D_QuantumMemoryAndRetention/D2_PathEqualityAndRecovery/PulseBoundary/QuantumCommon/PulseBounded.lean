import QuantumCommon.PulseMaximum
import QuantumCommon.PulseRecoverNorm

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

open Complex.HadamardThreeLines

structure PulseClosed (K : CPTPMap ι κ) (Λ : Set ℂ)
    (A : ℂ → Fin K.krausLen → Matrix κ ι ℂ) (S : Matrix κ κ ℂ) : Prop where
  interior : verticalStrip 0 1 ⊆ Λ
  continuous : ∀ i j k, ContinuousOn (fun z => A z i j k) (verticalClosedStrip 0 1)
  bounded : ∃ M : ℝ, ∀ z ∈ verticalClosedStrip 0 1, (pulseInner (A z) (A z)).re ≤ M
  edge : ∀ z : ℂ, z.re = 1 →
    ∃ (L U : Matrix ι ι ℂ) (E M : Matrix κ κ ℂ),
      U * Uᴴ = 1 ∧ K.apply (L * Lᴴ) ≤ M * Mᴴ ∧ (E*M) * (E*M)ᴴ = S ∧
      A z = fun j => E * K.kraus j * L * U

theorem pulse_closed_small
    (h : PulseTest X Y W ρ ω K Λ T) (hcl : PulseClosed K Λ T (σ ⊗ₖ ω))
    (hx : ∀ t, X t ∈ unitaryGroup ι ℂ)
    (hy : ∀ t, Y t ∈ unitaryGroup κ ℂ) (hw : ∀ t, W t ∈ unitaryGroup τ ℂ)
    (hr : ρ.PosDef) (ha : ω.PosDef) (ht : trace ρ = 1) (hs : trace σ = 1)
    (hω : trace ω = 1) : pulseSmall T := by
  apply pulse_small_of_max
  apply pulse_maximum (fun z hz i j k => h.analytic i j k z (hcl.interior hz))
    hcl.continuous hcl.bounded
  · intro z hz
    have he : T z = fun j =>
        (Y z.im ⊗ₖ W z.im)ᴴ * K.kraus j * (X z.im ⊗ₖ W z.im) * CFC.sqrt (ρ ⊗ₖ ω) := by
      funext j
      have hh := h.values z.im j
      rwa [show (z.im:ℂ)*Complex.I = z by apply Complex.ext <;> simp [hz]] at hh
    rw [he,pulse_recover_left K (hr.kronecker ha).posSemidef
      (pulse_recover_unitary (hx z.im) (hw z.im)).1
      (pulse_recover_unitary (hy z.im) (hw z.im)).2,trace_kronecker,ht,hω]
    simp
  intro z hz
  obtain ⟨L,U,E,M,hu,hb,he,ht'⟩ := hcl.edge z hz
  have h₁ := pulse_recover_right K hu hb he
  rw [trace_kronecker,hs,hω,one_mul] at h₁
  rw [ht']
  exact h₁.1

end QuantumCommon
