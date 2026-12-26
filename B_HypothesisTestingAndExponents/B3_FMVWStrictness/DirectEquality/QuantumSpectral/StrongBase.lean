import QuantumSpectral.TensorTests
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}

open ZeroInterDuality

def StateFamily (S : Set (Space m)) : Prop :=
  S.Nonempty ∧ ∀ Z ∈ S, Z.PosSemidef ∧ Z.trace = 1

def Readout (m n : ℕ) (f : Space m → ℝ) : Prop :=
  ∃ T : Space (m^n), Eff T ∧ ∀ Z : Space m, Z.PosSemidef →
    f Z = expectation (matTensorPow Z n) T

def StrongFeasible (S T : Set (Space m)) (n : ℕ) (r p : ℝ) : Prop :=
  ∃ f, Readout m n f ∧ (∀ Z ∈ S, p ≤ f Z) ∧ ∀ Z ∈ T, f Z ≤ Real.exp (-(n : ℝ)*r)

def bestSuccess (S T : Set (Space m)) (n : ℕ) (r : ℝ) : ℝ :=
  sSup {p | StrongFeasible S T n r p}

def strongRate (S T : Set (Space m)) (r : ℝ) : ℝ :=
  sInf {a | ∃ n : ℕ, 0 < n ∧ -Real.log (bestSuccess S T n r) / n = a}

end QuantumSpectral
