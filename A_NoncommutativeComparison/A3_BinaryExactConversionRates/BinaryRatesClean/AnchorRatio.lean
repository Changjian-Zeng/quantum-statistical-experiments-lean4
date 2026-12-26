import LevelCost
import StrictSample

noncomputable section
namespace AnchorLift
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 5000000

open Matrix QuantumCommon QCert BlockDiagMemory WordFixed RegularBridge WindowBridge
open ConsumerShift ConsumerColumn ConsumerResolvent TernaryLift Real
open scoped Kronecker

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {n : ℕ} {h g t : ℝ}

open JointGrid
variable {k₀ : ℕ} {u : Charts Z} {v : Charts Y} {c : ℝ}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
include hz hy hY

def RatioPlan (u : Charts Z) (v : Charts Y) (k₀ a b : ℕ) : Prop :=
  ∀ k, k₀ ≤ k → 2 ≤ k → ∀ t : ℝ, 0 < t →
    PinnedAux (tensorPowerMat (baseState u) a) (tensorPowerMat (baseState v) b)
      (fun l => tensorPowerMat (weakRoot u k l) a)
      (fun l => tensorPowerMat (weakRoot v k l) b) (weakPower k) t

omit hY in
theorem ratio_plan {a b : ℕ} (p : RatioPlan u v k₀ a b) :
    PinnedPlan (blockChart u a) (blockChart v b) k₀ 0 := by
  intro k ge kt t ht
  rw [base_tensor,base_tensor]
  have f : weakRoot (blockChart u a) k = fun l => tensorPowerMat (weakRoot u k l) a :=
    funext (fun l => weak_tensor hz u l.val a)
  have g : weakRoot (blockChart v b) k = fun l => tensorPowerMat (weakRoot v k l) b :=
    funext (fun l => weak_tensor hy v l.val b)
  rw [f,g]
  exact p k ge kt t ht

theorem ratio_floor (lt : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : RatioPlan u v k₀ a b)
    {r : ℝ} (hr : 0 ≤ r) (l : r*a < b) : EventuallyFloor (plainBlocks Z Y) r :=
  pinned_strict hz hy hY lt ha hb (plan_grid (ratio_plan hz hy p)) hr l

end AnchorLift
#print axioms AnchorLift.RatioPlan
#print axioms AnchorLift.ratio_plan
#print axioms AnchorLift.ratio_floor
