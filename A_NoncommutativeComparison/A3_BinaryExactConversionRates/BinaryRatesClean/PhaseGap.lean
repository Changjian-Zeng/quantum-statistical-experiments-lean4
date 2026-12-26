import PhaseFullScale
import PhaseCompatible
import PhaseMonotone
import JointPhase

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 
variable (k : PhaseLabel L) (W : Packet L)

open Real
theorem phase_scalar (y : L → ℝ) :
    readOp k (scalarInput y) = exp (CircleLimits.slope (freq k) y) • (1 : Sq Unit) :=
  scalar_complete (compatible_read k) (freq_total k) (read_upper k) y

theorem phase_tilt : LabelScale (freq (L := L)) readOp :=
  fun i => label_tilt (freq_total i) (compatible_read i) (phase_scalar i)

theorem gap_le (j : PhaseLabel L) (C : ℝ) (h : ∀ a b : L, W.val a ≤ exp C • W.val b) :
    readOp k W ≤ exp (C * gapMass k j) • readOp j W := by
  classical
  let i := joinLabel k j
  let X := packetOf (fun p : L × L => W.val p.1) (fun p => W.hp p.1)
  let Y := packetOf (fun p : L × L => W.val p.2) (fun p => W.hp p.2)
  let y := fun p : L × L => if p.1 = p.2 then (0 : ℝ) else -C
  have a : readOp i X = readOp k W := read_pull k W i Prod.fst (fun _ => rfl)
  have b : readOp i Y = readOp j W := read_pull j W i Prod.snd (fun _ => rfl)
  have v : readOp i X ≤ readOp i (tiltPacket Y y) := by
    apply read_mono i (fun p => W.hp p.1) (fun p => (W.hp p.2).smul (exp_pos (-y p)))
    intro p
    by_cases r : p.1 = p.2
    · simp [y,r]
    · simp only [y,r,↓reduceIte,neg_neg]
      exact h _ _
  have e : CircleLimits.slope (freq i) y = -C * gapMass k j := gap_slope k j (-C)
  rw [a,phase_tilt i Y y,b,e,neg_mul,neg_neg] at v
  exact v

end CircleRead
#print axioms CircleRead.phase_scalar
#print axioms CircleRead.phase_tilt
#print axioms CircleRead.gap_le
