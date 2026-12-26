import QuantumCommon.Core

/-! The Euclidean norm of a finite complex vector. -/
noncomputable section
namespace QuantumCommon
open Matrix

variable {F : Type} [Fintype F]

def waveNorm (x : F → ℂ) : ℝ := Real.sqrt (∑ i, ‖x i‖ ^ 2)

theorem waveNorm_sq (x : F → ℂ) : waveNorm x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem waveNorm_nonneg (x : F → ℂ) : 0 ≤ waveNorm x := Real.sqrt_nonneg _

theorem waveNorm_inner (x : F → ℂ) : waveNorm x ^ 2 = (star x ⬝ᵥ x).re := by
  rw [waveNorm_sq]
  simp only [dotProduct, Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]

end QuantumCommon
