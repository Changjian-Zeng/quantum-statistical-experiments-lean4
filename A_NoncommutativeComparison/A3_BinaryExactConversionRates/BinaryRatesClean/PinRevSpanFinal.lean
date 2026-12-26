import PinTableResult

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real Filter
open JointGrid (Packet OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000
open ArcOrder WordFixed AnchorLift

def Restoration : Prop :=
  ∀ {L : Type} [Finite L] {w : L → ℝ}, OpenPowers w →
    ∀ Y : Packet (Option L), (Y.val none).trace.re = 1 → DiffRecovery w Y

namespace Restoration
variable (cert : Restoration)
    {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {S : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hs : ∀ i, IsQuantumState (S i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts S) (v : Charts B) {R : ℝ}

include cert

theorem charts (hB : HasAnchor B) : Restorable hy v := by
  intro k hk b _
  have : Finite (Nodes k) := nodes_finite hk
  apply cert (nodes_open hk)
  change (tensorPowerMat (baseState v) b).trace.re = 1
  rw [tensorPowerMat_trace,(base_state hy hB v).2,one_pow,Complex.one_re]

include hs hy
section Strict
variable (lt : LinearMap.range (S 0).mulVecLin < LinearMap.range (S 1).mulVecLin)
    (hB : HasAnchor B)
include lt hB

theorem strict_iff (hr : 0 ≤ R) :
    StrictAt S B R ↔ R ∈ lowerBounds (properValues u v hs hy) :=
  strict_original hs hy u v lt hB (cert.charts hy v hB) hr

theorem strict_optimum : BinaryOptimum S B (tableValue (properValues u v hs hy)) :=
  strict_original_optimum hs hy u v lt hB (cert.charts hy v hB)

theorem strict_tests :
    ∀ a b : ℕ, 0 < a → 0 < b → CompactAnchorTest S B a b →
      ∃ x ∈ properValues u v hs hy, x < (b:ℝ)/a :=
  (proper_strict_tests hs hy u v lt hB).mp (fun _ hr => (cert.strict_iff hs hy u v lt hB hr).mpr)

end Strict
variable (u' : Charts (swapPair S)) (v' : Charts (swapPair B))
    (s : LinearMap.range (S 0).mulVecLin = LinearMap.range (S 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
include s t

theorem paired_iff (hr : 0 ≤ R) :
    StrictAt S B R ↔ R ∈ lowerBounds (equalValues u v u' v' hs hy) :=
  paired_original hs hy u v u' v' s t (cert.charts hy v t.le)
    (cert.charts (swap_state hy) v' (anchor_swap t.ge)) hr

theorem paired_optimum : BinaryOptimum S B (tableValue (equalValues u v u' v' hs hy)) :=
  paired_original_optimum hs hy u v u' v' s t (cert.charts hy v t.le)
    (cert.charts (swap_state hy) v' (anchor_swap t.ge))

theorem paired_tests (ne : B 0 ≠ B 1) :
    sInf (blockTests S B) = sInf (equalValues u v u' v' hs hy) := by
  rw [equal_gap hs hy u v u' v' s t ne,← cut_by_blocks hs hy]
  exact fun _ hr => (cert.paired_iff hs hy u v u' v' s t hr).mpr

theorem both_iff (hr : 0 ≤ R) :
    StrictAt S B R ↔ R ∈ lowerBounds (properValues u v hs hy ∪
      properValues u' v' (swap_state hs) (swap_state hy)) := by
  rw [paired_both hs hy u v u' v' s t hr,lowerBounds_union,lowerBounds_union]
  constructor
  · exact fun h => ⟨fun _ a => h.1 (Or.inl a),fun _ a => h.2 (Or.inl a)⟩
  rintro ⟨p,q⟩
  exact ⟨measured_of_recovery hs hy u v s.le t.le hr p (cert.charts hy v t.le),
    measured_of_recovery (swap_state hs) (swap_state hy) u' v' (anchor_swap s.ge)
      (anchor_swap t.ge) hr q (cert.charts (swap_state hy) v' (anchor_swap t.ge))⟩

theorem both_optimum : BinaryOptimum S B (tableValue (properValues u v hs hy ∪
    properValues u' v' (swap_state hs) (swap_state hy))) :=
  table_optimum hs hy _ (fun _ => cert.both_iff hs hy u v u' v' s t)

theorem lower_equiv : lowerBounds (equalValues u v u' v' hs hy) =
    lowerBounds (properValues u v hs hy ∪ properValues u' v' (swap_state hs) (swap_state hy)) := by
  ext r
  rcases le_total 0 r with h|h
  · exact (cert.paired_iff hs hy u v u' v' s t h).symm.trans (cert.both_iff hs hy u v u' v' s t h)
  have z : StrictAt S B 0 := fun _ hr l => (l.not_ge hr).elim
  have a := (cert.paired_iff hs hy u v u' v' s t le_rfl).mp z
  have b := (cert.both_iff hs hy u v u' v' s t le_rfl).mp z
  exact iff_of_true (fun _ e => h.trans (a e)) (fun _ e => h.trans (b e))

theorem both_tests (ne : B 0 ≠ B 1) :
    sInf (blockTests S B) = sInf (properValues u v hs hy ∪
      properValues u' v' (swap_state hs) (swap_state hy)) := by
  let A := equalValues u v u' v' hs hy
  let C := properValues u v hs hy ∪ properValues u' v' (swap_state hs) (swap_state hy)
  have e : lowerBounds A = lowerBounds C := cert.lower_equiv hs hy u v u' v' s t
  have a : A.Nonempty := equal_nonempty hs hy u v u' v' t ne
  have c : C.Nonempty := by
    obtain ⟨x,hx⟩ := a
    by_contra h
    have b : x+1 ∈ lowerBounds C := fun y hy => (h ⟨y,hy⟩).elim
    rw [← e] at b
    exact (lt_add_one x).not_ge (b hx)
  have z : 0 ∈ lowerBounds A := (cert.paired_iff hs hy u v u' v' s t le_rfl).mp
    (fun _ hr l => (l.not_ge hr).elim)
  have y : 0 ∈ lowerBounds C := e ▸ z
  rw [cert.paired_tests hs hy u v u' v' s t ne]
  change sInf A = sInf C
  apply le_antisymm
  · apply le_csInf c
    change sInf A ∈ lowerBounds C
    rw [← e]
    exact fun _ h => csInf_le ⟨0,z⟩ h
  apply le_csInf a
  change sInf C ∈ lowerBounds A
  rw [e]
  exact fun _ h => csInf_le ⟨0,y⟩ h

end Restoration
end PinnedRates

#print axioms PinnedRates.Restoration
#print axioms PinnedRates.Restoration.charts
#print axioms PinnedRates.Restoration.strict_iff
#print axioms PinnedRates.Restoration.strict_optimum
#print axioms PinnedRates.Restoration.strict_tests
#print axioms PinnedRates.Restoration.paired_iff
#print axioms PinnedRates.Restoration.paired_optimum
#print axioms PinnedRates.Restoration.paired_tests
#print axioms PinnedRates.Restoration.both_iff
#print axioms PinnedRates.Restoration.both_optimum
#print axioms PinnedRates.Restoration.lower_equiv
#print axioms PinnedRates.Restoration.both_tests