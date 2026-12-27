import LpiMeet
import LpiChoose
import LpiGlueFinal

namespace LocalPolynomialInterpolation
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

open SupportCompletion NonorthogonalBalancing MvPolynomial
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}
local notation "Pol" => MvPolynomial (D × D) ℂ
variable {T : Type} [DecidableEq T] [Fintype T]

def Grid (P : Finset T → Sq D) : Prop :=
  (∀ s, P s * P s = P s) ∧ (∀ s t, s ⊆ t → Below (P s) (P t)) ∧
  (∀ s t, DefectIdeal (P (s ∩ t)) ≤ DefectIdeal (P s) ⊔ DefectIdeal (P t)) ∧
  P univ = 1

def Jet (Q : Sq D) (b : ℕ) (M : ℝ) (g : ℕ → Pol) : Prop :=
  g 0 = 1 ∧ (∀ i, (g i).IsHomogeneous i) ∧ (∀ i, Sand Q Q (g i) = g i) ∧
  (∀ i, b < i → g i = 0) ∧ (∀ i, Mass (Scale 1) (g i) ≤ M)

def MatchJet (P U : Sq D) (l : ℕ) (f g : ℕ → Pol) : Prop :=
  ∀ n, g n - SeriesMove (Letter (P-U)) f n ∈ (DefectIdeal P)^l


end LocalPolynomialInterpolation
