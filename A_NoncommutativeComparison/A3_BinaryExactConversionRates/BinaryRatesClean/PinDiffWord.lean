import PinDiffCore
import MatrixTensor
import TypeCount

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open JointLift JointGrid
variable {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype E] {A B a b : ℝ} {T H : Sq I} {K : E → Matrix O I ℂ}

open CongruentForms

def DiffFrequency {I E : Type} [Fintype I] [DecidableEq I]
    (G : E → Sq (Fin n → I)) (t : ℝ) : Prop :=
  ∀ V : Sq I, Vᴴ * V = 1 → ∀ j a b l,
    (wordType b l : ℝ) + t < wordType a l →
    (tensorPowerMat V n * G j * (tensorPowerMat V n)ᴴ) a b = 0

def DiffWord (Y : Packet (Option L)) : Prop :=
  ∃ H : ℝ, ∀ η δ s₀ : ℝ, 0 < η → 0 < δ → 0 < s₀ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ σ : Sq (Fin n → Y.D), IsQuantumState σ →
        σ ≤ exp (ε*n) • tensorPowerMat (Y.val none) n →
        ∃ (E : Type) (_ : Fintype E) (G : E → Sq (Fin n → Y.D)) (s : ℝ),
          let F := exp (H*n*s) • massPower (tensorPowerMat (Y.val none) n) s
          let K := fun j => F * G j * F
          0 < s ∧ s < s₀ ∧
          diffApply K σ ≤ tensorPowerMat (Y.val none) n ∧
          1-η ≤ (diffApply K σ).trace.re ∧
          diffAdj K 1 ≤ (1:Sq (Fin n → Y.D)) ∧
          diffApply G 1 ≤ exp (δ*n) • (1:Sq (Fin n → Y.D)) ∧
          diffAdj G 1 ≤ exp (δ*n) • (1:Sq (Fin n → Y.D)) ∧
          DiffFrequency G (δ*n)

end PinnedRates
#print axioms PinnedRates.DiffFrequency
#print axioms PinnedRates.DiffWord
