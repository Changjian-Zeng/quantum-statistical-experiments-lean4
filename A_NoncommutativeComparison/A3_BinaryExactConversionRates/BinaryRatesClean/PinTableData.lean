import PinTableKraus

noncomputable section
namespace StateWindow
open Matrix QuantumCommon QCert BlockDiagMemory PinnedRates Real
open scoped MatrixOrder ComplexOrder Kronecker ComplexConjugate
set_option maxHeartbeats 1800000
variable {I : Type} [Fintype I] [DecidableEq I]
  {A B C D F P Q R : Sq I} {U V W : Sq (I × I)} {a b c : ℝ}

def dressed (F : Sq I) (W : Sq (I × I)) (j : I × I) := F * unravel W j * F

def initial (F : Sq I) (W R : Sq (I × I)) (j : I × I) := dressed F W j + unravel R j

structure StepData (W R : Sq (I × I)) (F P σ : Sq I) (ρ t : ℝ) : Prop where
  state : IsQuantumState P
  input : IsQuantumState σ
  first : diffApply (initial F W R) σ ≤ P
  total : 1 - 2*ρ ≤ (diffApply (initial F W R) σ).trace.re
  norm : diffAdj (initial F W R) 1 ≤ (1:Sq I)
  error : diffApply (unravel R) σ ≤ ρ • P
  loss : diffAdj (unravel R) 1 ≤ ρ • (1:Sq I)
  row : diffApply (unravel W) 1 ≤ exp t • (1:Sq I)
  col : diffAdj (unravel W) 1 ≤ exp t • (1:Sq I)

def Adjust : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ {I : Type} [Fintype I] [DecidableEq I] {W R : Sq (I × I)}
      {F P σ : Sq I} {t : ℝ}, StepData W R F P σ ρ t →
      ∃ x : ℝ, diffApply (dressed F (x • W)) σ ≤ P ∧
        1-η ≤ (diffApply (dressed F (x • W)) σ).trace.re ∧
        diffAdj (dressed F (x • W)) 1 ≤ (1:Sq I) ∧
        diffApply (unravel (x • W)) 1 ≤ exp t • (1:Sq I) ∧
        diffAdj (unravel (x • W)) 1 ≤ exp t • (1:Sq I)

end StateWindow
#print axioms StateWindow.dressed
#print axioms StateWindow.initial
#print axioms StateWindow.StepData
#print axioms StateWindow.Adjust
