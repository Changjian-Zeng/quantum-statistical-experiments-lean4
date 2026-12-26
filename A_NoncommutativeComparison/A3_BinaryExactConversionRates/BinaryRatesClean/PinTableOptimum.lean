import PinTablePhysical
import PinDiffBinary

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

include hs hy

theorem table_optimal : BinaryOptimum S B (tableQuantumValue hs hy) :=
  physical_recovery.table_quantum_optimum hs hy

theorem table_physical :
    asymptoticRateOf (plainBlocks S B) = tableQuantumValue hs hy ∧
    asymptoticRateOf (overlapBlocks S B) = tableQuantumValue hs hy ∧
    ∀ R : ℝ, (∀ r : ℝ, 0 ≤ r → r < R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Φ : CPTPMap (Fin n → I) (Fin ⌊r * n⌋₊ → G), ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (S i) n) = tensorPowerMat (B i) ⌊r * n⌋₊) ↔
      ENNReal.ofReal R ≤ tableQuantumValue hs hy :=
  physical_recovery.table_physical hs hy

theorem table_below (hr : 0 ≤ R) (lt : ENNReal.ofReal R < tableQuantumValue hs hy) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Φ : CPTPMap (Fin n → I) (Fin ⌊R * n⌋₊ → G), ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (S i) n) = tensorPowerMat (B i) ⌊R * n⌋₊ :=
  physical_recovery.table_below hs hy hr lt

theorem table_equals_grid : tableQuantumValue hs hy = quantumValue hs hy :=
  physical_recovery.table_equals_grid hs hy

variable (u' : Charts (swapPair S)) (v' : Charts (swapPair B))

theorem table_independent : tableBinaryValue hs hy u v u' v' = tableQuantumValue hs hy :=
  physical_recovery.table_independent hs hy u v u' v'

theorem table_mesh (p : Charts (reverseRows S)) (q : Charts (reverseRows B)) (k₀ : ℕ) :
    tableBinaryValue hs hy u v u' v' = binaryValue hs hy u v p q k₀ :=
  physical_recovery.table_mesh hs hy u v u' v' p q k₀

theorem table_joint
    (s : LinearMap.range (S 0).mulVecLin = LinearMap.range (S 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin) :
    BinaryOptimum S B (tableValue (properValues u v hs hy ∪
      properValues u' v' (swap_state hs) (swap_state hy))) :=
  physical_recovery.both_optimum hs hy u v u' v' s t

end PinnedRates
#print axioms PinnedRates.table_optimal
#print axioms PinnedRates.table_physical
#print axioms PinnedRates.table_below
#print axioms PinnedRates.table_equals_grid
#print axioms PinnedRates.table_independent
#print axioms PinnedRates.table_mesh
#print axioms PinnedRates.table_joint
