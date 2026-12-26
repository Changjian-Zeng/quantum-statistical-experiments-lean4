import PinTableSlopes

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ} {X Y Z T : Packet (Option L)}

open ArcOrder WordFixed AnchorLift
open scoped ENNReal
open CatalystCenterPetz (asymptoticRateOf)
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {S : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hs : ∀ i, IsQuantumState (S i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts S) (v : Charts B) {k : ℕ} {R : ℝ}

def tableValue (E : Set ℝ) := sInf (ENNReal.ofReal '' E)

include hs hy

theorem table_optimum (E : Set ℝ)
    (h : ∀ R : ℝ, 0 ≤ R → (StrictAt S B R ↔ R ∈ lowerBounds E)) :
    BinaryOptimum S B (tableValue E) := by
  apply pin_optimum hs hy
  have st := plain_stable S B (fun i => (hs i).2) (fun i => (hy i).2)
  have zero := (h 0 le_rfl).mp (fun r hr l => (l.not_ge hr).elim)
  have le (R : ℝ) (nn : 0 ≤ R) : ENNReal.ofReal R ≤ tableValue E ↔ R ∈ lowerBounds E := by
    refine ⟨fun l x hx => (ENNReal.ofReal_le_ofReal_iff (zero hx)).mp
      (l.trans (sInf_le ⟨x,hx,rfl⟩)),fun g => le_sInf ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ENNReal.ofReal_le_ofReal (g hx)
  have same (R : ℝ) : ENNReal.ofReal R ≤ asymptoticRateOf (plainBlocks S B) ↔
      ENNReal.ofReal R ≤ tableValue E := by
    rcases le_total R 0 with e|e
    · rw [ENNReal.ofReal_of_nonpos e]
      simp
    exact (pin_floor_iff st).trans ((h R e).trans (le R e).symm)
  have comp (x y : ℝ≥0∞) (a : ∀ R : ℝ, ENNReal.ofReal R ≤ x → ENNReal.ofReal R ≤ y) :
      x ≤ y := by
    have e := pin_value_eq (min_le_left x y)
      (fun R hr => le_min hr (a R hr))
    exact e.ge.trans (min_le_right _ _)
  exact le_antisymm (comp _ _ (fun R => (same R).mp)) (comp _ _ (fun R => (same R).mpr))

variable (lt : LinearMap.range (S 0).mulVecLin < LinearMap.range (S 1).mulVecLin)
    (hB : HasAnchor B)
include lt hB

theorem strict_measured (hr : 0 ≤ R) :
    StrictAt S B R ↔ R ∈ lowerBounds (measuredValues hs hy u v) :=
  ⟨measured_of_strict hs hy u v lt.le hB hr,
    fun p => (single_pin_iff hs hy hB u v lt 0).mpr
      (grid_of_measured hs hy u v lt.le hB hr p)⟩

theorem strict_optimum : BinaryOptimum S B (tableValue (measuredValues hs hy u v)) :=
  table_optimum hs hy _ (fun _ => strict_measured hs hy u v lt hB)

theorem strict_original (repair : Restorable hy v) (hr : 0 ≤ R) :
    StrictAt S B R ↔ R ∈ lowerBounds (properValues u v hs hy) := by
  rw [strict_measured hs hy u v lt hB hr]
  exact ⟨fun p _ x => p (Or.inl x),fun p => measured_of_recovery hs hy u v lt.le hB hr p repair⟩

theorem strict_original_optimum (repair : Restorable hy v) :
    BinaryOptimum S B (tableValue (properValues u v hs hy)) :=
  table_optimum hs hy _ (fun _ => strict_original hs hy u v lt hB repair)

theorem strict_original_tests :
    (∀ a b : ℕ, 0 < a → 0 < b → CompactAnchorTest S B a b →
      ∃ x ∈ properValues u v hs hy, x < (b:ℝ)/a) ↔
    ∀ R : ℝ, 0 ≤ R → R ∈ lowerBounds (properValues u v hs hy) →
      R ∈ lowerBounds (tangentValues hs hy u v) := by
  rw [← proper_strict_tests hs hy u v lt hB]
  constructor
  · intro h R hr p
    have a := (strict_measured hs hy u v lt hB hr).mp (h R hr p)
    exact fun _ q => a (Or.inr q)
  · intro h R hr p
    apply (strict_measured hs hy u v lt hB hr).mpr
    rw [measuredValues,lowerBounds_union]
    exact ⟨p,h R hr p⟩

end PinnedRates
#print axioms PinnedRates.tableValue
#print axioms PinnedRates.table_optimum
#print axioms PinnedRates.strict_measured
#print axioms PinnedRates.strict_optimum
#print axioms PinnedRates.strict_original
#print axioms PinnedRates.strict_original_optimum
#print axioms PinnedRates.strict_original_tests
