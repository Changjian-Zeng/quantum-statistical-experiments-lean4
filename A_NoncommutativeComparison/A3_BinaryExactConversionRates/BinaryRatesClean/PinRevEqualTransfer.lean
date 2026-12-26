import PinRevTransfer
import EqualTables
import PinTableBounds

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

open SlopeForms PeakForms TargetForms CircleRead ArcOrder
open WordFixed ArcForms
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {R : ℝ} {X Y : Packet L}

theorem lower_unrestricted [Nonempty X.D] [Nonempty Y.D]
    (h : Ordinary c g) (e : ∑ i, w i * c i = 1)
    (p : ∀ j k, 0 < tableOrder w j k → AtSlope R (directPair j k) (tableOrder w j k) X Y) :
    log (g X) ≤ R * log (g Y) := by
  have a (j : JointIndex c) :
      ∃ d : JointData j, ∀ i, d.p i = j.w →
        R * (-log (traceValue (outputMap d i) (∑ l, c l) Y)) ≤
          -log (traceValue (outputMap d i) (∑ l, c l) X) := by
    obtain ⟨d,s⟩ := phase_certified (Pairs L) j.w j.law.1 j.law.2.1
    let A := realFamily (Pairs L)
    refine ⟨⟨A.I,A.p,A.N,A.M,d,s⟩,?_⟩
    intro i eq
    let k : PhaseLabel (Pairs L) := i
    change freq k = j.w at eq
    have t : 0 < tableOrder w (leftLabel k) (rightLabel k) := by
      rw [← table_order_join,join_marginals,eq,order_normalized h e]
      exact div_pos h.degree (mul_pos two_pos j.ht)
    have b := p (leftLabel k) (rightLabel k) t
    rw [AtSlope,table_trace,table_trace,join_marginals,eq,order_normalized h e] at b
    change R * (-log (traceValue (raisedRead (2*j.θ) (TargetForms.overlap (A.N i) (A.M i))) _ Y))
      ≤ -log (traceValue (raisedRead (2*j.θ) (TargetForms.overlap (A.N i) (A.M i))) _ X)
    rw [overlap_trace_power d i Y,overlap_trace_power d i X]
    exact b
  obtain ⟨I,M,m,pk,q⟩ := joint_peak_witness (X:=X) (Y:=Y) (R:=R) h a
  simpa only [mul_neg,neg_le_neg_iff] using slope_from_peak h m pk q

variable {G : Type} [Fintype G] [DecidableEq G] {Z : Fin 2 → Sq D} {B : Fin 2 → Sq G}

def unitInput (u : Charts Z) (hz : ∀ i, IsQuantumState (Z i)) : Packet (Fin 2) :=
  plusInput (sample u hz id (fun _ => 1))

theorem unit_log (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hZ : HasAnchor Z) (hY : HasAnchor B) (u : Charts Z) (v : Charts B)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (unitValues u v hz hy))
    {c : Fin 2 → ℝ} {f : Packet (Fin 2) → ℝ} (h : Ordinary c f) (d : ∑ i, c i = 1) :
    log (f (unitInput u hz)) ≤ R * log (f (unitInput v hy)) := by
  have nu : Nonempty u.F := anchor_nonempty hz u hZ
  have nv : Nonempty v.F := anchor_nonempty hy v hY
  let _ : Nonempty (unitInput u hz).D := nu
  let _ : Nonempty (unitInput v hy).D := nv
  apply lower_unrestricted (w := fun _ => 1) h (by simpa only [one_mul] using d)
  intro j k q
  have b := pair_actual hz hy u v (PinnedRates.table_initial hz hy) id (fun _ => 1)
    j k (fun _ => one_pos) (fun _ => le_rfl) q
  exact trace_ratio_bound hr b (fun _ z => p ⟨j,k,q,z⟩)

end PinRev
#print axioms PinRev.lower_unrestricted
#print axioms PinRev.unitInput
#print axioms PinRev.unit_log