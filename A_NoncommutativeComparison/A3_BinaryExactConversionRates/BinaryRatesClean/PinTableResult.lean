import PinTableEqual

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

theorem tangent_recovery (hS : HasAnchor S) (hB : HasAnchor B)
    (inc : ∀ k : ℕ, ∀ hk : 2 ≤ k,
      Increasing (nodes_open hk) (chartPacket u hs hk) (chartPacket v hy hk) R)
    (repair : Restorable hy v) :
    R ∈ lowerBounds (tangentValues hs hy u v) := by
  rintro _ ⟨k,hk,d,lt,rfl⟩
  exact (le_div_iff_of_neg lt).mpr (derivative_slope hs hy hS hB u v hk (inc k hk)
    (repair k hk) d.val d.norm d.scalar d.prod d.mono)

variable (u' : Charts (swapPair S)) (v' : Charts (swapPair B))
    (s : LinearMap.range (S 0).mulVecLin = LinearMap.range (S 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
include hs hy s t

theorem paired_original (f : Restorable hy v) (g : Restorable (swap_state hy) v') (hr : 0 ≤ R) :
    StrictAt S B R ↔ R ∈ lowerBounds (equalValues u v u' v' hs hy) := by
  rw [paired_measured hs hy u v u' v' s t hr,pairedValues,lowerBounds_union,lowerBounds_union]
  refine ⟨And.left,fun p => ⟨p,?_⟩⟩
  obtain ⟨a,b⟩ := paired_increasing hs hy u v u' v' s t hr
    (fun _ h => p (Or.inl (Or.inr h)))
  exact ⟨tangent_recovery hs hy u v s.le t.le a f,
    tangent_recovery (swap_state hs) (swap_state hy) u' v' (anchor_swap s.ge)
      (anchor_swap t.ge) b g⟩

theorem paired_original_optimum (f : Restorable hy v) (g : Restorable (swap_state hy) v') :
    BinaryOptimum S B (tableValue (equalValues u v u' v' hs hy)) :=
  table_optimum hs hy _ (fun _ => paired_original hs hy u v u' v' s t f g)

theorem paired_original_tests (ne : B 0 ≠ B 1) :
    sInf (blockTests S B) = sInf (equalValues u v u' v' hs hy) ↔
    ∀ R : ℝ, 0 ≤ R → R ∈ lowerBounds (equalValues u v u' v' hs hy) →
      R ∈ lowerBounds (tangentValues hs hy u v) ∧
      R ∈ lowerBounds (tangentValues (swap_state hs) (swap_state hy) u' v') := by
  rw [equal_gap hs hy u v u' v' s t ne,← cut_by_blocks hs hy]
  constructor
  · intro h R hr p
    have a := (paired_measured hs hy u v u' v' s t hr).mp (h R hr p)
    rw [pairedValues,lowerBounds_union,lowerBounds_union] at a
    exact a.2
  · intro h R hr p
    apply (paired_measured hs hy u v u' v' s t hr).mpr
    rw [pairedValues,lowerBounds_union,lowerBounds_union]
    exact ⟨p,h R hr p⟩

theorem paired_both (hr : 0 ≤ R) :
    StrictAt S B R ↔ R ∈ lowerBounds (measuredValues hs hy u v ∪
      measuredValues (swap_state hs) (swap_state hy) u' v') := by
  rw [lowerBounds_union]
  constructor
  · intro g
    have e := swap_closure ((strict_closure hs hy hr).mp g)
    exact ⟨measured_of_strict hs hy u v s.le t.le hr g,
      measured_of_strict (swap_state hs) (swap_state hy) u' v'
        (anchor_swap s.ge) (anchor_swap t.ge) hr
        ((strict_closure (swap_state hs) (swap_state hy) hr).mpr e)⟩
  rintro ⟨a,b⟩
  exact (paired_grid hs hy u v u' v' s t).mpr ⟨grid_of_measured hs hy u v s.le t.le hr a,
    grid_of_measured (swap_state hs) (swap_state hy) u' v' (anchor_swap s.ge)
      (anchor_swap t.ge) hr b⟩

end PinnedRates
#print axioms PinnedRates.tangent_recovery
#print axioms PinnedRates.paired_original
#print axioms PinnedRates.paired_original_optimum
#print axioms PinnedRates.paired_original_tests
#print axioms PinnedRates.paired_both
