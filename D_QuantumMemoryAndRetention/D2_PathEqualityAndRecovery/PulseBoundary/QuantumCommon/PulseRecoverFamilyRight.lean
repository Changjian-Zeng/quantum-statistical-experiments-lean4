import QuantumCommon.PulseReturnNormalize

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem pulse_recover_normalize {H : Matrix ι ι ℂ} (hh : star H = H)
    (A : Matrix ι ι ℂ) (B ω : Matrix κ κ ℂ) {z : ℂ} (hz : z.re = 1) :
    (pulseNormalize H A z ⊗ₖ B) * (pulseState H ⊗ₖ ω) * (pulseNormalize H A z ⊗ₖ B)ᴴ =
      (trace (exp H))⁻¹ • ((A*Aᴴ) ⊗ₖ (B*ω*Bᴴ)) := by
  have he := pulse_normalize_state hh A z.im
  rw [show 1 + (z.im:ℂ) * Complex.I = z by apply Complex.ext <;> simp [hz]] at he
  dsimp only at he
  rw [conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,he]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [mul_assoc]

end QuantumCommon
