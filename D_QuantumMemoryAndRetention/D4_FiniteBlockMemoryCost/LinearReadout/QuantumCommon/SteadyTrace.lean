import QuantumCommon.SteadyMarginal

/-! Cancellation of auxiliary observables in a stationary comparison. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped Kronecker

variable {F E β : Type} [Fintype F] [Fintype E] [Fintype β]

/-- Equality of marginals suffices. The joint output may be correlated. -/
theorem steady_trace [DecidableEq F] [DecidableEq E]
    (ρ : Matrix F F ℂ) (ω : Matrix β β ℂ) (Ω : Matrix (E × β) (E × β) ℂ)
    (hρ : IsQuantumState ρ) (hfix : auxMarginal Ω = ω) (A : Matrix β β ℂ) :
    (((1 : Matrix E E ℂ) ⊗ₖ A) * Ω).trace =
      (((1 : Matrix F F ℂ) ⊗ₖ A) * (ρ ⊗ₖ ω)).trace := by
  rw [← aux_trace_mul, hfix, ← mul_kronecker_mul, Matrix.one_mul,
    trace_kronecker, hρ.2, one_mul]

theorem steady_system [DecidableEq β] (ρ : Matrix F F ℂ) (ω : Matrix β β ℂ)
    (hω : IsQuantumState ω) (H : Matrix F F ℂ) :
    ((H ⊗ₖ (1 : Matrix β β ℂ)) * (ρ ⊗ₖ ω)).trace = (H * ρ).trace := by
  rw [← mul_kronecker_mul, Matrix.one_mul, trace_kronecker, hω.2, mul_one]

end QuantumCommon
