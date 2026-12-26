import SinglePinRate

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

open scoped ENNReal Classical
open CatalystCenterPetz (asymptoticRateOf)

def PinCriterion (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (FcAtLeastOne (fcBlock Z a) (fcBlock Y b) ↔
      (fcLimit (fcBlock Z a) (fcBlock Y b) {0} = 0 ∧
       fcLimit (fcBlock Z a) (fcBlock Y b) {1} = 0))

theorem pin_range_block (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (a : ℕ) :
    LinearMap.range (fcBlock Z a 0).mulVecLin = LinearMap.range (fcBlock Z a 1).mulVecLin :=
  le_antisymm (tensor_range_mono e.le a) (tensor_range_mono e.ge a)

theorem pin_reverse_cost (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) :
    fcLimit Z Y {1} = fcLimit (reverseRows Z) (reverseRows Y) {0} := by
  have t := reverse_limit (reverseRows Z) (reverseRows Y)
  rwa [reverse_twice,reverse_twice] at t

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (e : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (f : LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y) (u' : Charts (reverseRows Z)) (v' : Charts (reverseRows Y))
include hz hy e f

theorem pin_joint_mesh (k₀ a b : ℕ) :
    (MeshAt (fcBlock Z a) (fcBlock Y b) k₀ 0 ∧
      MeshAt (reverseRows (fcBlock Z a)) (reverseRows (fcBlock Y b)) k₀ 0) ↔
      GridBlock hz hy u v k₀ a b ∧
      GridBlock (reverse_state hz) (reverse_state hy) u' v' k₀ a b := by
  rw [both_meshes (fcBlock_state hz a) (fcBlock_state hy b) (pin_range_block e a)
    (pin_range_block f b) k₀,pin_reverse_cost,reverse_block,reverse_block,
    single_pin_block hz hy e.le f.le u v k₀ a b,
    single_pin_block (reverse_state hz) (reverse_state hy) e.ge f.ge u' v' k₀ a b]

theorem pin_joint_block (k₀ : ℕ) (criterion : PinCriterion Z Y) (ha : 0 < a) (hb : 0 < b) :
    FcAtLeastOne (fcBlock Z a) (fcBlock Y b) ↔
      GridBlock hz hy u v k₀ a b ∧
      GridBlock (reverse_state hz) (reverse_state hy) u' v' k₀ a b := by
  rw [criterion a b ha hb, ← pin_joint_mesh hz hy e f u v u' v' k₀ a b,
    both_meshes (fcBlock_state hz a) (fcBlock_state hy b) (pin_range_block e a)
      (pin_range_block f b) k₀]

theorem pin_joint_upper (k₀ : ℕ) :
    asymptoticRateOf (plainBlocks Z Y) ≤
      min (gridValue hz hy u v k₀)
        (gridValue (reverse_state hz) (reverse_state hy) u' v' k₀) := by
  refine le_min (pin_value_upper hz hy e.le f.le u v k₀) ?_
  have h := pin_value_upper (reverse_state hz) (reverse_state hy) e.ge f.ge u' v' k₀
  rwa [reverse_blocks] at h

theorem single_pin_joint_rate (k₀ : ℕ) (criterion : PinCriterion Z Y) :
    asymptoticRateOf (plainBlocks Z Y) =
      min (gridValue hz hy u v k₀)
        (gridValue (reverse_state hz) (reverse_state hy) u' v' k₀) := by
  refine pin_value_eq (pin_joint_upper hz hy e f u v u' v' k₀) fun R h => ?_
  apply (pin_floor_iff (plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2))).mpr
  intro r hr lt
  obtain ⟨a,b,ha,hb,lo,hi⟩ := single_rational hr lt
  obtain ⟨x,y⟩ := le_min_iff.mp h
  have d := (pin_value_iff hz hy e.le f.le u v k₀).mp x
  have g := (pin_value_iff (reverse_state hz) (reverse_state hy) e.ge f.ge u' v' k₀).mp y
  apply WindowBridge.ungroup hz hy ha hb hr lo
  apply (pin_joint_block hz hy e f u v u' v' k₀ criterion ha hb).mpr
  exact ⟨single_pin_round hz hy f.le u v d hi.le,
    single_pin_round (reverse_state hz) (reverse_state hy) f.ge u' v' g hi.le⟩

theorem single_pin_joint_iff (k₀ : ℕ) (criterion : PinCriterion Z Y) :
    (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z Y) r) ↔
      GridBound hz hy u v k₀ R ∧
      GridBound (reverse_state hz) (reverse_state hy) u' v' k₀ R := by
  rw [← pin_floor_iff (plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2)),
    single_pin_joint_rate hz hy e f u v u' v' k₀ criterion,le_min_iff,
    pin_value_iff hz hy e.le f.le u v k₀,
    pin_value_iff (reverse_state hz) (reverse_state hy) e.ge f.ge u' v' k₀]

end PinnedRates
#print axioms PinnedRates.PinCriterion
#print axioms PinnedRates.pin_range_block
#print axioms PinnedRates.pin_reverse_cost
#print axioms PinnedRates.pin_joint_mesh
#print axioms PinnedRates.pin_joint_block
#print axioms PinnedRates.pin_joint_upper
#print axioms PinnedRates.single_pin_joint_rate
#print axioms PinnedRates.single_pin_joint_iff