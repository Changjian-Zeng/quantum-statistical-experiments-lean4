import QuantumCommon.GapTrial

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

open Real
open scoped Classical

def gapPhase (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

theorem phase_norm (t : ℝ) : ‖gapPhase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

def probeChar {I J : Type} [Fintype I] (p : J → I → ℝ) (x : I → ℝ)
    (t : ℝ) (j : J) : ℂ := ∑ i, (p j i : ℂ) * gapPhase (t * x i)


end QuantumCommon
