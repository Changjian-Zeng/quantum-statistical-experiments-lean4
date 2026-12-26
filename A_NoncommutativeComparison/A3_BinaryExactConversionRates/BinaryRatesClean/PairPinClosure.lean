import PairPinTransfer
import TwinPinResult
import StrictSample

noncomputable section
namespace PinnedRates.Faithful
open JointGrid (Packet)
open Matrix QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1900000

open AnchorLift
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (f : LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin)
include hz hy e f

theorem same_support :
    FcAtLeastOne Z Y ↔ fcLimit Z Y {0} = 0 ∧ fcLimit Z Y {1} = 0 :=
  same_support_of_joint hz hy e f (fun {_ _} x y ne a b m =>
    TwinPin.pair_joint x y ne a b m)

theorem same_meshes (k₀ : ℕ) :
    FcAtLeastOne Z Y ↔ MeshAt Z Y k₀ 0 ∧ MeshAt (reverseRows Z) (reverseRows Y) k₀ 0 :=
  (same_support hz hy e f).trans (both_meshes hz hy e f k₀).symm

theorem same_ratio {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∀ r : ℝ, 0 ≤ r → r < (b:ℝ) / a → EventuallyFloor (plainBlocks Z Y) r) ↔
      fcLimit (fcBlock Z a) (fcBlock Y b) {0} = 0 ∧
      fcLimit (fcBlock Z a) (fcBlock Y b) {1} = 0 :=
  (block_ratio hz hy ha hb).trans
    (same_support (fcBlock_state hz a) (fcBlock_state hy b)
      (le_antisymm (tensor_range_mono e.le a) (tensor_range_mono e.ge a))
      (le_antisymm (tensor_range_mono f.le b) (tensor_range_mono f.ge b)))

end PinnedRates.Faithful
#print axioms PinnedRates.Faithful.same_support
#print axioms PinnedRates.Faithful.same_meshes
#print axioms PinnedRates.Faithful.same_ratio