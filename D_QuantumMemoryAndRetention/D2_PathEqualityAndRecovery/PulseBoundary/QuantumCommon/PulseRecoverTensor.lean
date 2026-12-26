import QuantumCommon.PulseRecoverEdge
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]

theorem pulse_recover_unitary {Y : Matrix κ κ ℂ} {W : Matrix α α ℂ}
    (hy : Y ∈ unitaryGroup κ ℂ) (hw : W ∈ unitaryGroup α ℂ) :
    Y ⊗ₖ W ∈ unitaryGroup (κ × α) ℂ := by
  constructor
  · change (Y ⊗ₖ W)ᴴ * (Y ⊗ₖ W) = 1
    rw [conjTranspose_kronecker,← mul_kronecker_mul,show Yᴴ * Y = 1 from hy.1,
      show Wᴴ * W = 1 from hw.1,one_kronecker_one]
  · change (Y ⊗ₖ W) * (Y ⊗ₖ W)ᴴ = 1
    rw [conjTranspose_kronecker,← mul_kronecker_mul,show Y * Yᴴ = 1 from hy.2,
      show W * Wᴴ = 1 from hw.2,one_kronecker_one]

theorem pulse_recover_tensor (K : CPTPMap (ι × α) (κ × α))
    {ρ : Matrix ι ι ℂ} {ω : Matrix α α ℂ} (hp : ρ.PosDef) (hw : ω.PosDef)
    {τ : Type} {X : τ → Matrix ι ι ℂ} {Y : τ → Matrix κ κ ℂ} {W : τ → Matrix α α ℂ}
    (hy : ∀ t, Y t ∈ unitaryGroup κ ℂ) (hu : ∀ t, W t ∈ unitaryGroup α ℂ)
    (hf : ∀ t j, (Y t ⊗ₖ W t)ᴴ * K.kraus j * (X t ⊗ₖ W t) * CFC.sqrt (ρ ⊗ₖ ω) =
      K.kraus j * CFC.sqrt (ρ ⊗ₖ ω)) :
    ∀ t j, K.kraus j * (X t ⊗ₖ W t) = (Y t ⊗ₖ W t) * K.kraus j :=
  pulse_recover_intertwine K (hp.kronecker hw)
    (X:=fun t => X t ⊗ₖ W t) (Y:=fun t => Y t ⊗ₖ W t)
    (fun t => (pulse_recover_unitary (hy t) (hu t)).2) hf

end QuantumCommon
