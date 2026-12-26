import QuantumSpectral.PathLoss
import QuantumSpectral.CompactRate
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality

def expectation (Z T : Space m) : ℝ := (Z*T).trace.re

def Trial (m n : ℕ) (f : Space m → ℝ) : Prop :=
  ∃ T : Space (m^n), T.PosSemidef ∧ ∀ Z : Space m, Z.PosSemidef →
    f Z = expectation (matTensorPow Z n) T

end QuantumSpectral
