import QuantumCommon.CarryShort
import QuantumCommon.CarryTrace

/-! A bound on exact self-conversion from unequal supports. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι τ α : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype α] [DecidableEq α] {X Y : Matrix ι ι ℂ} {V F G : Matrix ι τ ℂ}
  {D : Matrix α α ℂ} {n m : ℕ}

omit [DecidableEq ι] [DecidableEq τ] in
theorem carry_missing_image (hg : Y * G = V)
    (hne : ¬ LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    V * Vᴴ * X ≠ X := by
  intro he
  apply hne
  rintro _ ⟨x, rfl⟩
  refine ⟨(G * Vᴴ * X) *ᵥ x, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hg, he]

/-- One row whose support extends beyond another forces the copy bound
as soon as the shorted comparison has been obtained. -/
theorem carry_short_self [Nonempty α] [Nonempty τ]
    (Φ : CPTPMap ((Fin n → τ) × α) ((Fin m → τ) × α))
    (hx : IsQuantumState X) (hv : Vᴴ * V = 1) (hf : X * F = V) (hg : Y * G = V)
    (hne : ¬ LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin)
    (hd : D.PosDef)
    (h : Φ.apply (tensorPowerMat (Vᴴ * F)⁻¹ n ⊗ₖ D) ≤ tensorPowerMat (Vᴴ * F)⁻¹ m ⊗ₖ D) :
    m ≤ n := by
  have hi : ∀ x, V *ᵥ x = 0 → x = 0 := by
    intro x hh
    have ht := congrArg (fun v => Vᴴ *ᵥ v) hh
    simpa only [mulVec_mulVec, hv, one_mulVec, mulVec_zero] using ht
  have hp := (layer_solution_pd hx.1 hf hi).inv
  exact carry_trace_self Φ hp.posSemidef hd (carry_trace_positive hp)
    (carry_short_trace_lt_one hx hv hf (carry_missing_image hg hne)) h

end QuantumCommon
