import InteriorArcRate
import AnchorComparison

namespace PacketSystems
open Matrix QCert BlockDiagMemory QuantumCommon

variable {h a b : ℕ} [Nonempty (Fin h)] [Nonempty (Fin a)] [Nonempty (Fin b)]
    {X : Fin h → Sq (Fin a)} {Y : Fin h → Sq (Fin b)}
    {τ : Sq (Fin a)} {σ : Sq (Fin b)}
    (hx : ∀ i, IsQuantumState (X i)) (hy : ∀ i, IsQuantumState (Y i))
    (hτ : IsFaithfulState τ) (hσ : IsFaithfulState σ)

/-- All six protocols may use the same nearby target family. -/
theorem free_arcs :
    (interiorTests hx hy hτ hσ ↔ FreeNear X Y (JointReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ FreeNear X Y (EqualBlocks X)) ∧
    (interiorTests hx hy hτ hσ ↔ FreeNear X Y (CommonReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ FreeNear X Y (WitnessReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ FreeNear X Y (CoveredReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ FreeNear X Y (PreparedReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ FreeNear X Y (AtLeastOne X)) := by
  rw [← interior_weak hx hy hτ hσ]
  exact free_comparison hx hy

/-- A target row containing the support of every target row can be kept fixed. -/
theorem anchor_arcs (j : Fin h)
    (hs : ∀ i, LinearMap.range (Y i).mulVecLin ≤ LinearMap.range (Y j).mulVecLin) :
    (interiorTests hx hy hτ hσ ↔ ∀ t ∈ Set.Ioo (0:ℝ) 1, StrictGain X (resetRows Y j t)) ∧
    (interiorTests hx hy hτ hσ ↔ NearbyBlocks Y j (JointReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ NearbyBlocks Y j (EqualBlocks X)) ∧
    (interiorTests hx hy hτ hσ ↔ NearbyBlocks Y j (CommonReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ NearbyBlocks Y j (WitnessReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ NearbyBlocks Y j (CoveredReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ NearbyBlocks Y j (PreparedReturn X)) ∧
    (interiorTests hx hy hτ hσ ↔ NearbyBlocks Y j (AtLeastOne X)) := by
  rw [← interior_weak hx hy hτ hσ]
  exact anchor_comparison hx hy j hs

end PacketSystems
