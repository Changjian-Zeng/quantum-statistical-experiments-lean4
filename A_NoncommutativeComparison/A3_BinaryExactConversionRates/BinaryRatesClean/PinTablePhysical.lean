import PinTableJoint
import PinOrdLimitAdjust
import PinRevSpanWord
import PinRevSpanFinal
import PinDiffResult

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

theorem physical_recovery : Restoration := by
  intro L fin w hw Y hy
  exact DiffWord.recovery hw hy
    (StateWindow.diff_word StateWindow.assemble PinOrd.adjust (Y.hp none) (diff_state Y hy))

theorem derivative_table (hS : HasAnchor S) (hB : HasAnchor B) (hr : 0 ≤ R)
    (p : R ∈ lowerBounds (fixedValues u v hs hy)) :
    R ∈ lowerBounds (tangentValues hs hy u v) :=
  tangent_recovery hs hy u v hS hB (fun _ hk => positive_slope hs hy hS hB u v hk hr p)
    (physical_recovery.charts hy v hB)

include hs hy
section Strict
variable (lt : LinearMap.range (S 0).mulVecLin < LinearMap.range (S 1).mulVecLin)
    (hB : HasAnchor B)
include lt hB

theorem proper_optimum : BinaryOptimum S B (tableValue (properValues u v hs hy)) :=
  physical_recovery.strict_optimum hs hy u v lt hB

theorem proper_test :
    ∀ a b : ℕ, 0 < a → 0 < b → CompactAnchorTest S B a b →
      ∃ x ∈ properValues u v hs hy, x < (b:ℝ)/a :=
  physical_recovery.strict_tests hs hy u v lt hB

theorem proper_grid (k₀ : ℕ) :
    GridBound hs hy u v k₀ R ↔ R ∈ lowerBounds (properValues u v hs hy) := by
  rcases le_total 0 R with h|h
  · exact (single_pin_iff hs hy hB u v lt k₀).symm.trans
      (physical_recovery.strict_iff hs hy u v lt hB h)
  exact iff_of_true ((single_pin_iff hs hy hB u v lt k₀).mp
    (fun r g l => (l.not_ge (h.trans g)).elim)) (fun _ x => h.trans (proper_zero hs hy u v lt.le hB x))

theorem proper_value (k₀ : ℕ) : gridValue hs hy u v k₀ = tableValue (properValues u v hs hy) :=
  (single_pin_rate hs hy hB u v lt k₀).symm.trans (proper_optimum hs hy u v lt hB).rate

end Strict

variable (u' : Charts (swapPair S)) (v' : Charts (swapPair B))
    (s : LinearMap.range (S 0).mulVecLin = LinearMap.range (S 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
include s t

theorem equal_optimum : BinaryOptimum S B (tableValue (equalValues u v u' v' hs hy)) :=
  physical_recovery.paired_optimum hs hy u v u' v' s t

theorem equal_test (ne : B 0 ≠ B 1) :
    sInf (blockTests S B) = sInf (equalValues u v u' v' hs hy) :=
  physical_recovery.paired_tests hs hy u v u' v' s t ne

theorem equal_two : lowerBounds (equalValues u v u' v' hs hy) =
    lowerBounds (properValues u v hs hy ∪ properValues u' v' (swap_state hs) (swap_state hy)) :=
  physical_recovery.lower_equiv hs hy u v u' v' s t

theorem equal_value :
    min (gridValue hs hy u v 0) (gridValue (swap_state hs) (swap_state hy) u' v' 0) =
      tableValue (equalValues u v u' v' hs hy) := by
  have e : ∀ (X : Fin 2 → Sq I) (Y : Fin 2 → Sq G)
      (p : ∀ i, IsQuantumState (X i)) (q : ∀ i, IsQuantumState (Y i)),
      X = reverseRows S → Y = reverseRows B → ∀ (a : Charts X) (b : Charts Y),
        min (gridValue hs hy u v 0) (gridValue p q a b 0) =
          asymptoticRateOf (plainBlocks S B) := by
    rintro _ _ p q rfl rfl a b
    exact (joint_rate hs hy s t u v a b 0).symm
  exact (e _ _ (swap_state hs) (swap_state hy) (table_swap _).symm (table_swap _).symm
    u' v').trans (equal_optimum hs hy u v u' v' s t).rate

#print axioms PinOrd.whole
end PinnedRates
#print axioms PinnedRates.physical_recovery
#print axioms PinnedRates.derivative_table
#print axioms PinnedRates.proper_optimum
#print axioms PinnedRates.proper_test
#print axioms PinnedRates.proper_grid
#print axioms PinnedRates.proper_value
#print axioms PinnedRates.equal_optimum
#print axioms PinnedRates.equal_test
#print axioms PinnedRates.equal_two
#print axioms PinnedRates.equal_value
