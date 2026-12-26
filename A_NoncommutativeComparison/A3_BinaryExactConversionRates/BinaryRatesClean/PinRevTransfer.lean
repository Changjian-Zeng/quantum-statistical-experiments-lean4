import RealFamily
import RowTransfer
import TableSlope

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

open SlopeForms PeakForms TargetForms CircleRead ArcOrder
open NearForms CommonForms RayForms LayerForms
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {R : ℝ} {X Y : Packet L}

theorem order_normalized (_h : Ordinary c g) (e : ∑ i, w i * c i = 1)
    (j : JointIndex c) :
    pairOrder w j.w = (∑ i, c i) / (2 * j.θ) := by
  have m (i : L) : pairMass j.w i = 2 * j.θ * degreePart c i :=
    (j.law.2.2 (some i)).trans (mul_assoc _ _ _).symm
  have v : (∑ i, w i * pairMass j.w i) = (2 * j.θ) * ∑ i, w i * degreePart c i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [m,mul_left_comm]
  have d : (∑ i, w i * degreePart c i) = (∑ i, c i)⁻¹ := by
    simp only [degreePart,← mul_div_assoc,← Finset.sum_div,e,one_div]
  rw [pairOrder,v,d,_root_.mul_inv_rev,inv_inv,div_eq_mul_inv]

theorem higher_data (h : Ordinary c g) (e : ∑ i, w i * c i = 1)
    (p : ∀ j k, 0 < tableOrder w j k →
      R * log (traceValue (directPair j k) (tableOrder w j k) Y) ≤
        log (traceValue (directPair j k) (tableOrder w j k) X))
    (j : JointIndex c) :
    ∃ d : JointData j, ∀ i, d.p i = j.w →
      R * log (traceValue (outputMap d i) (∑ l, c l) Y) ≤
        log (traceValue (outputMap d i) (∑ l, c l) X) := by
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
  rw [table_trace,table_trace,join_marginals,eq,order_normalized h e] at b
  change R * log (traceValue (raisedRead (2*j.θ) (TargetForms.overlap (A.N i) (A.M i))) _ Y)
    ≤ log (traceValue (raisedRead (2*j.θ) (TargetForms.overlap (A.N i) (A.M i))) _ X)
  rw [overlap_trace_power d i Y,overlap_trace_power d i X]
  exact b

theorem upper_transfer [Nonempty X.D] [Nonempty Y.D] (h : Ordinary c g)
    (e : ∑ i, w i * c i = 1)
    (p : ∀ j k, 0 < tableOrder w j k →
      R * log (traceValue (directPair j k) (tableOrder w j k) Y) ≤
        log (traceValue (directPair j k) (tableOrder w j k) X)) :
    R * log (g Y) ≤ log (g X) := by
  choose A q using higher_data h e p
  have r := dual_of_vectors h (family_reading h A)
  have t := strict_iff_read.mp (strict_of_dual h r)
  have pk := peak_from_layers h (restores h) t
  let W : Bool → Packet L := fun b => if b then X else Y
  have nw : ∀ j, Nonempty (W j).D := by
    intro j
    cases j
    · exact inferInstanceAs (Nonempty Y.D)
    · exact inferInstanceAs (Nonempty X.D)
  let S : Set (Bool → ℝ) := {v | R * v false ≤ v true}
  have hs : IsClosed S :=
    isClosed_le (continuous_const.mul (continuous_apply false)) (continuous_apply true)
  exact peak_log_closed h (family_compatible A) pk W nw hs (fun i => q i.1 i.2.val i.2.property)

end PinRev
#print axioms PinRev.order_normalized
#print axioms PinRev.higher_data
#print axioms PinRev.upper_transfer