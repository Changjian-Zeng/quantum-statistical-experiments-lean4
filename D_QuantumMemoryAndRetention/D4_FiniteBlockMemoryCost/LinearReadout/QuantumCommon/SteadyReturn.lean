import QuantumCommon.CarryChannel
import QuantumCommon.SteadyCompress

/-! Compression preserves a stationary ancillary state. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  {b r : ℕ} {ω : Matrix (Fin b) (Fin b) ℂ}

/-- The same compressed state occurs on the input and output sides of the restricted channel. -/
theorem steady_return (Φ : CPTPMap (F × Fin b) (E × Fin b))
    {ρ : Matrix F F ℂ} {J : Matrix (Fin b) (Fin r) ℂ}
    (hω : IsQuantumState ω) (hfix : auxMarginal (Φ.apply (ρ ⊗ₖ ω)) = ω)
    (hW : J * Jᴴ * ω = ω)
    (hU : ((1 : Matrix F F ℂ) ⊗ₖ J)ᴴ * ((1 : Matrix F F ℂ) ⊗ₖ J) = 1)
    (hV : ((1 : Matrix E E ℂ) ⊗ₖ J)ᴴ * ((1 : Matrix E E ℂ) ⊗ₖ J) = 1)
    (he : ∀ j, ((1 : Matrix E E ℂ) ⊗ₖ J) *
      (((1 : Matrix E E ℂ) ⊗ₖ J)ᴴ * Φ.kraus j * ((1 : Matrix F F ℂ) ⊗ₖ J)) =
      Φ.kraus j * ((1 : Matrix F F ℂ) ⊗ₖ J)) :
    IsQuantumState (Jᴴ * ω * J) ∧
    auxMarginal ((carry_channel Φ ((1 : Matrix F F ℂ) ⊗ₖ J) ((1 : Matrix E E ℂ) ⊗ₖ J)
      hU hV he).apply (ρ ⊗ₖ (Jᴴ * ω * J))) = Jᴴ * ω * J := by
  constructor
  · refine ⟨hω.1.conjTranspose_mul_mul_same J, ?_⟩
    rw [trace_mul_comm, ← Matrix.mul_assoc, hW, hω.2]
  let U := (1 : Matrix F F ℂ) ⊗ₖ J
  let V := (1 : Matrix E E ℂ) ⊗ₖ J
  have hW' : ω * (J * Jᴴ) = ω := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hω.1.isHermitian.eq] using
      congrArg Matrix.conjTranspose hW
  have hj : J * (Jᴴ * ω * J) * Jᴴ = ω := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.mul_assoc, hW']
  have hu : U * (ρ ⊗ₖ (Jᴴ * ω * J)) * Uᴴ = ρ ⊗ₖ ω := by
    unfold U
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hj]
  have hv : Vᴴ * V = 1 := hV
  have ht := carry_channel_apply Φ U V hU hV he (ρ ⊗ₖ (Jᴴ * ω * J))
  rw [hu] at ht
  have hr : (carry_channel Φ U V hU hV he).apply (ρ ⊗ₖ (Jᴴ * ω * J)) =
      Vᴴ * Φ.apply (ρ ⊗ₖ ω) * V := by
    rw [← ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul,
      Matrix.mul_assoc _ Vᴴ V, hv, Matrix.mul_one]
  exact (congrArg auxMarginal hr).trans ((aux_compress J _).trans (by rw [hfix]))

end QuantumCommon
