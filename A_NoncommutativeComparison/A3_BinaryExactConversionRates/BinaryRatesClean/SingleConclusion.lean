import RootRecovery
import ActiveRead
import GramChange
import ContractStep

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter JointLift
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

open WordFixed
variable {G : Type} [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {r : ℝ} {k₀ a b : ℕ}

theorem from_active_blocks [Nonempty G] (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (Y i)) (hnz : Z 0 * Z 1 ≠ 0) (hny : Y 0 * Y 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (ha : 0 < a) (hb : 0 < b) (hcmp : AtCompare Z Y a b) (hm : HasMeet Y)
    {u : Charts Z} {v : Charts Y}
    (h : ActiveGrid u v hz hy k₀ (fun x y => x ^ a ≤ y ^ b))
    (hr : 0 ≤ r) (lt : r*a < b) : EventuallyFloor (plainBlocks Z Y) r :=
  rate_of_readings hz hy hnz hny h₀ h₁ ha hb hcmp hm (active_blocks.mp h) hr lt

#check positive_support
#check signed_slope
#check active_large
#check from_active_blocks
#check ordinary_roots
#check RootValues.unique
#check RootValues.estimate

end SingleSign
#print axioms SingleSign.from_active_blocks
