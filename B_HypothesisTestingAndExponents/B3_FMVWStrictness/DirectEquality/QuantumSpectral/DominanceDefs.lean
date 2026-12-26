import QuantumSpectral.TensorTests
import QuantumSpectral.Multiplicative

noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ}
open ZeroInterDuality Filter
variable {I : Type} [Fintype I] (A : I → Space m) (C : Space m)

def TrialMax : Prop :=
  ∀ (n : ℕ) (f : Space m → ℝ), Trial m n f → ∃ i, f C ≤ f (A i)

def MixedDom (n : ℕ) (w : I → ℝ) : Prop :=
  matTensorPow C n ≤ ∑ i, w i • matTensorPow (A i) n

def FixedDom : Prop :=
  ∃ w : I → ℝ, Prior w ∧ ∀ n : ℕ, MixedDom A C n w

def VaryingDom : Prop :=
  ∀ n : ℕ, ∃ w : I → ℝ, Prior w ∧ MixedDom A C n w

def SparseDom : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop,
    matTensorPow C n ≤ scale ε n • ∑ i, matTensorPow (A i) n

def SparseTrials : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ∀ f : Space m → ℝ, Trial m n f →
    f C ≤ scale ε n * ∑ i, f (A i)

def CommonPrior : Prop :=
  ∃ w : I → ℝ, Prior w ∧
    ∀ (n : ℕ) (f : Space m → ℝ), Trial m n f → f C ≤ ∑ i, w i * f (A i)

end QuantumSpectral
