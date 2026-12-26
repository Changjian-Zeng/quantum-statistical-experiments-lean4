import QuantumSpectral.FiniteInterior
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality

def body (X : Space m) : (n : ℕ) → Space (m^n)
  | 0 => 0
  | n+1 => matTensor (body X n) (1 : Space m) + matTensor (1 : Space (m^n)) X

theorem power_unit (m n : ℕ) : matTensorPow (1 : Space m) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change matTensor (matTensorPow (1 : Space m) n) (1 : Space m) = _
    rw [ih,matTensor_one]
    rfl

end QuantumSpectral