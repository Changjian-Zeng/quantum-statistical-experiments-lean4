import PinDiffTransport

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

def DiffSlice (H : Sq I) (K : E → Sq I) (t : ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (P : U → Sq I) (m : U → ℝ),
    ProjectionFamily P ∧ (Fintype.card U : ℝ) ≤ exp t ∧ binEval P m = H ∧
    (∀ a, 0 < m a) ∧ ∀ a b j, exp t * m b < m a → P a * K j * P b = 0

def DiffBand (Y : Packet (Option L)) : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      ∀ σ : Sq (Fin n → Y.D), IsQuantumState σ →
        σ ≤ exp (ε*n) • tensorPowerMat (Y.val none) n →
        ∃ (E : Type) (_ : Fintype E) (K : E → Sq (Fin n → Y.D)),
          diffApply K σ ≤ tensorPowerMat (Y.val none) n ∧
          1-η ≤ (diffApply K σ).trace.re ∧
          diffApply K 1 ≤ exp (δ*n) • (1:Sq (Fin n → Y.D)) ∧
          diffAdj K 1 ≤ (1:Sq (Fin n → Y.D)) ∧
          ∀ i, DiffSlice (tensorPowerMat (Y.val (some i)) n) K (δ*n)

end PinnedRates
#print axioms PinnedRates.DiffSlice
#print axioms PinnedRates.DiffBand
