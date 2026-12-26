import PinOrdMap
import PinOrdSign
import PinTableBounds
import PinnedChart

noncomputable section
namespace PinOrd
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter Topology
open JointGrid SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1600000

open ArcOrder WordFixed CircleRead SlopeForms
variable {L : Type} [Fintype L] [DecidableEq L] {w : L → ℝ} {f : Packet L → ℝ}
    {R : ℝ} {X Y : Packet L}

theorem log_transfer (hw : ClosedPowers w) (r : ClosedReading w f)
    [Nonempty X.D] [Nonempty Y.D]
    (t : ∀ (P : L → Prop) [DecidablePred P], (∃ i, P i) →
      SignedRows realFamily (selected w P) R (trim P X) (trim P Y)) :
    log (f X) ≤ R * log (f Y) := by
  obtain ⟨P,dp,hP,c,g,T,h,e⟩ := closed_form hw r
  have : Nonempty {i // P i} := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  have : Nonempty (trim P X).D := ‹Nonempty X.D›
  have : Nonempty (trim P Y).D := ‹Nonempty Y.D›
  rw [e,e]
  have d := signed_transfer phase_certified (t P hP) h
  simpa only [mul_neg,neg_le_neg_iff] using d

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

theorem log_sample
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : HasAnchor Z) (hY : HasAnchor Y) (u : Charts Z) (v : Charts Y)
    (hr : 0 ≤ R) (p : R ∈ lowerBounds (fixedValues u v hz hy))
    (a : L → Fin 2) (hw : ClosedPowers w) (r : ClosedReading w f)
    (h0 : ∀ i, a i = 0 → w i = 1) (h1 : ∀ i, a i = 1 → w i < 1) :
    log (f (sample u hz a w)) ≤ R * log (f (sample v hy a w)) := by
  have : Nonempty (sample u hz a w).D := anchor_nonempty hz u hZ
  have : Nonempty (sample v hy a w).D := anchor_nonempty hy v hY
  refine log_transfer hw r ?_
  intro P dp hP
  have : Nonempty {i // P i} := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  exact PinnedRates.table_lower hz hy hZ hY u v hr p (fun i : {i // P i} => a i.val)
    (selected w P) (fun i => h0 i.val) (fun i => h1 i.val)
    (fun i => ⟨(hw i.val).1,(hw i.val).2.2⟩)

def row (L : Type) : Option L → Fin 2
  | none => 0
  | some _ => 1

omit [Fintype L] [DecidableEq L] in
theorem row_zero {i : Option L} (h : row L i = 0) : powers w i = 1 := by
  cases i with
  | none => rfl
  | some j => simp [row] at h

omit [Fintype L] [DecidableEq L] in
theorem row_one (hw : OpenPowers w) {i : Option L} (h : row L i = 1) : powers w i < 1 := by
  cases i with
  | none => simp [row] at h
  | some j => exact (hw j).2.1

theorem sample_anchor {k : ℕ} (hz : ∀ i, IsQuantumState (Z i))
    (hZ : HasAnchor Z) (u : Charts Z) (hk : 2 ≤ k) :
    withAnchor (sample u hz (row (PinnedRates.Nodes k)) (powers (PinnedRates.weight k))) =
      PinnedRates.chartPacket u hz hk := by
  unfold withAnchor sample PinnedRates.chartPacket
  congr 1
  funext i
  cases i with
  | none =>
    exact anchor_sample hz u hZ (row (PinnedRates.Nodes k)) (powers (PinnedRates.weight k))
      none rfl rfl
  | some j => rfl

end PinOrd
#print axioms PinOrd.log_transfer
#print axioms PinOrd.log_sample
#print axioms PinOrd.row
#print axioms PinOrd.row_zero
#print axioms PinOrd.row_one
#print axioms PinOrd.sample_anchor
