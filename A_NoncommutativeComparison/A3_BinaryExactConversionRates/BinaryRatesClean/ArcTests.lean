import ArcPieces

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

def ArcSigned [DecidableEq L] (w : L → ℝ) (R : ℝ) (X Y : Packet L) : Prop :=
  ((∀ l, 0 < w l) → ∀ i : PhaseLabel (Pairs L), Steps i → (∀ l, 0 < pairMass (freq i) l) →
    AtSlope R (TargetForms.overlap (readOp i) (partner i)) (pairOrder w (freq i))
      (plusInput X) (plusInput Y)) ∧
  (∀ b, w b < 0 → (∀ l, l ≠ b → 0 < w l) → ∀ i : PhaseLabel L, Steps i →
    (∀ l, l ≠ b → 0 < freq i l) →
    AtSlope R (partner i) (singleOrder b w (freq i)) (minusInput b X) (minusInput b Y))

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r R : ℝ} {u : Charts Z} {v : Charts B}

def StepRows (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (R : ℝ) : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (a : K → Fin 2) (s : K → ℝ),
    RationalRows a s → ArcSigned s R (sample u hz a s) (sample v hy a s)

end CircleRead
#print axioms CircleRead.ArcSigned
#print axioms CircleRead.StepRows
