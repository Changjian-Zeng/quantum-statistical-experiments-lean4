import VariationalArcs
import ArcMarginal
import SandwichSwap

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

open PeakForms
theorem left_eval (i : PhaseLabel (Pairs L)) (W : Packet L) :
    directRead (reflect (leftLabel i)) (withIdentity W) = firstRead (readOp i) W := by
  rw [direct_eq]
  exact (direct_unique _ _ (read_pos i (sidePacket Prod.fst W))
    (reverse_value i (sidePacket Prod.fst W))).symm

theorem right_eval (i : PhaseLabel (Pairs L)) (W : Packet L) :
    directRead (rightLabel i) (withIdentity W) = secondRead (partner i) W := by
  rw [direct_eq]
  exact (direct_unique _ _ (read_pos (reflect i) (sidePacket Prod.snd W))
    (direct_value i (sidePacket Prod.snd W))).symm

theorem direct_trace (i : PhaseLabel (Pairs L)) (W : Packet L) (q : ℝ) :
    traceValue (directPair (leftLabel i) (rightLabel i)) q W =
      traceValue (TargetForms.overlap (readOp i) (partner i)) q W := by
  unfold traceValue directPair
  rw [left_eval,right_eval]
  exact sandwich_swap (read_pos (reflect i) (sidePacket Prod.snd W))
    (read_pos i (sidePacket Prod.fst W)) q

theorem direct_slope (i : PhaseLabel (Pairs L)) (w : L → ℝ) (R : ℝ) (X Y : Packet L) :
    AtSlope R (directPair (leftLabel i) (rightLabel i))
      (∑ l, w l * marginal (leftLabel i) (rightLabel i) l)⁻¹ X Y ↔
      AtSlope R (TargetForms.overlap (readOp i) (partner i)) (pairOrder w (freq i)) X Y := by
  simp only [AtSlope, direct_trace, pairOrder, marginal, marginal_sum]

end CircleRead
#print axioms CircleRead.left_eval
#print axioms CircleRead.right_eval
#print axioms CircleRead.direct_trace
#print axioms CircleRead.direct_slope
