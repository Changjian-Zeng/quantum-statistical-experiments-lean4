import DirectEnergy
import ArcTests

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

theorem direct_exists (i : PhaseLabel L) (W : Packet L) :
    ∃! A : Sq W.D, A.PosDef ∧ ∀ x, (star x ⬝ᵥ A *ᵥ x).re = directLow i W x :=
  ⟨partner i W,⟨read_pos (reflect i) W,direct_value i W⟩,fun _ h => direct_unique i W h.1 h.2⟩

def directRead (i : PhaseLabel L) (W : Packet L) : Sq W.D :=
  (direct_exists i W).exists.choose

theorem direct_eq (i : PhaseLabel L) (W : Packet L) : directRead i W = partner i W := by
  have h := (direct_exists i W).exists.choose_spec
  exact direct_unique i W h.1 h.2

def withIdentity (W : Packet L) : Packet (Option L) :=
  packetOf (extended W) (extended_pos W)

def directPair (a b : PhaseLabel (Option L)) (W : Packet L) : Sq W.D :=
  let M : Sq W.D := directRead (reflect a) (withIdentity W)
  let N : Sq W.D := directRead b (withIdentity W)
  CFC.sqrt N * M * CFC.sqrt N

def marginal (a b : PhaseLabel (Option L)) (l : L) :=
  freq a (some l) + freq b (some l)

def DirectSigned [DecidableEq L] (w : L → ℝ) (R : ℝ) (X Y : Packet L) : Prop :=
  ((∀ l, 0 < w l) → ∀ a b : PhaseLabel (Option L), Steps a → Steps b →
    (∀ l, 0 < marginal a b l) →
      AtSlope R (directPair a b) (∑ l, w l * marginal a b l)⁻¹ (plusInput X) (plusInput Y)) ∧
  (∀ b, w b < 0 → (∀ l, l ≠ b → 0 < w l) → ∀ i : PhaseLabel L, Steps i →
    (∀ l, l ≠ b → 0 < freq i l) →
    AtSlope R (directRead i) (singleOrder b w (freq i)) (minusInput b X) (minusInput b Y))

end CircleRead
#print axioms CircleRead.direct_exists
#print axioms CircleRead.directRead
#print axioms CircleRead.direct_eq
#print axioms CircleRead.withIdentity
#print axioms CircleRead.directPair
#print axioms CircleRead.marginal
#print axioms CircleRead.DirectSigned
