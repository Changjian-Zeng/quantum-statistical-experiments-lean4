import LpiEffBase

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial

variable {D : Type} [Fintype D]

scoped notation "Letter" => (fun {ι : Type} [Fintype ι] (A : Sq ι) =>
  ∑ x, ∑ y, C (σ := ι × ι) (A x y) * X (R := ℂ) (x,y))

scoped notation "Symbolic" => (fun {ι : Type} [Fintype ι] {n : ℕ} (A : Sq (Fin n → ι)) =>
  ∑ x, ∑ y, C (σ := ι × ι) (A x y) * ∏ j, X (R := ℂ) (x j,y j))

scoped notation "SeriesMove" => (fun {σ : Type} (t : MvPolynomial σ ℂ)
    (g : ℕ → MvPolynomial σ ℂ) (n : ℕ) =>
    ∑ j ∈ range (n+1), ((Nat.choose n j : ℕ) • (t^(n-j) * g j)))

theorem letter_zero : Letter (0 : Sq D) = 0 := by simp


end LocalPolynomialInterpolation
