import PinTableRates
import PinRevEqualResult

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

theorem table_swap (F : Fin 2 → Sq I) : reverseRows F = swapPair F := by
  funext i
  fin_cases i <;> rfl

variable (u' : Charts (swapPair S)) (v' : Charts (swapPair B))
    (s : LinearMap.range (S 0).mulVecLin = LinearMap.range (S 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)

def pairedValues : Set ℝ :=
  equalValues u v u' v' hs hy ∪ (tangentValues hs hy u v ∪
    tangentValues (swap_state hs) (swap_state hy) u' v')

include hs hy s t

theorem paired_grid :
    StrictAt S B R ↔ GridBound hs hy u v 0 R ∧
      GridBound (swap_state hs) (swap_state hy) u' v' 0 R := by
  have g : ∀ (F : Fin 2 → Sq I) (G' : Fin 2 → Sq G)
      (p : ∀ i, IsQuantumState (F i)) (q : ∀ i, IsQuantumState (G' i)),
      F = reverseRows S → G' = reverseRows B →
      ∀ (a : Charts F) (b : Charts G'),
        StrictAt S B R ↔ GridBound hs hy u v 0 R ∧ GridBound p q a b 0 R := by
    rintro _ _ p q rfl rfl a b
    exact joint_strict hs hy s t u v a b 0 R
  exact g _ _ (swap_state hs) (swap_state hy) (table_swap _).symm (table_swap _).symm u' v'

omit s t in
theorem grid_from_logs (hS : HasAnchor S) (hB : HasAnchor B) (hr : 0 ≤ R)
    (upp : R ∈ lowerBounds (upperValues u v hs hy))
    (inc : ∀ k : ℕ, ∀ hk : 2 ≤ k,
      Increasing (nodes_open hk) (chartPacket u hs hk) (chartPacket v hy hk) R)
    (diff : R ∈ lowerBounds (tangentValues hs hy u v)) : GridBound hs hy u v 0 R := by
  intro k _ hk z h
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  rcases h with ⟨σ,hn,sc,g,rfl⟩ | ⟨D,n,c,r,m,rfl⟩
  · rcases g with ⟨lt,a⟩ | ⟨lt,a⟩
    · exact inc k hk σ hn sc lt a
    · exact negative_slope hs hy hS hB u v hk hr upp σ hn sc lt a
  · let d : PinDifferential (nodes_open hk) := ⟨D,n,c,r,m⟩
    change d.read (chartPacket u hs hk) ≤ R * d.read (chartPacket v hy hk)
    rcases (d.nonpos (chart_drop v hy hB hk)).eq_or_lt with e|e
    · rw [e,mul_zero]
      exact d.nonpos (chart_drop u hs hS hk)
    exact (le_div_iff_of_neg e).mp (diff ⟨k,hk,d,e,rfl⟩)

theorem paired_increasing (hr : 0 ≤ R) (p : R ∈ lowerBounds (unitValues u v hs hy)) :
    (∀ k : ℕ, ∀ hk : 2 ≤ k,
      Increasing (nodes_open hk) (chartPacket u hs hk) (chartPacket v hy hk) R) ∧
    (∀ k : ℕ, ∀ hk : 2 ≤ k,
      Increasing (nodes_open hk) (chartPacket u' (swap_state hs) hk)
        (chartPacket v' (swap_state hy) hk) R) := by
  constructor
  · intro k hk f h c lt m
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (log_pos lt)]
    exact equal_positive_log hs hy s t u v hk hr p f h c m
  · intro k hk f h c lt m
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (log_pos lt)]
    exact equal_swap_log hs hy s t u v u' v' hk hr p f h c m

theorem paired_measured (hr : 0 ≤ R) :
    StrictAt S B R ↔ R ∈ lowerBounds (pairedValues hs hy u v u' v') := by
  rw [pairedValues,lowerBounds_union,lowerBounds_union]
  constructor
  · intro g
    obtain ⟨a,b⟩ := (paired_grid hs hy u v u' v' s t).mp g
    exact ⟨equal_closed hs hy u v u' v' s t ((strict_closure hs hy hr).mp g),
      tangent_of_grid hs hy u v a,tangent_of_grid (swap_state hs) (swap_state hy) u' v' b⟩
  rintro ⟨p,d,e⟩
  rw [equalValues,lowerBounds_union,lowerBounds_union,lowerBounds_union] at p
  obtain ⟨a,b⟩ := paired_increasing hs hy u v u' v' s t hr p.1.2
  exact (paired_grid hs hy u v u' v' s t).mpr
    ⟨grid_from_logs hs hy u v s.le t.le hr p.2.1 a d,
     grid_from_logs (swap_state hs) (swap_state hy) u' v' (anchor_swap s.ge)
        (anchor_swap t.ge) hr p.2.2 b e⟩

theorem paired_optimum : BinaryOptimum S B (tableValue (pairedValues hs hy u v u' v')) :=
  table_optimum hs hy _ (fun _ => paired_measured hs hy u v u' v' s t)

end PinnedRates
#print axioms PinnedRates.table_swap
#print axioms PinnedRates.pairedValues
#print axioms PinnedRates.paired_grid
#print axioms PinnedRates.grid_from_logs
#print axioms PinnedRates.paired_increasing
#print axioms PinnedRates.paired_measured
#print axioms PinnedRates.paired_optimum
