import SinglePinJoint
import BinaryResult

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

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (u : Charts Z) (v : Charts Y) (u' : Charts (reverseRows Z)) (v' : Charts (reverseRows Y))

def squareValue (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) : ℝ≥0∞ :=
  if Z 0 * Z 1 = 0 ∨ Y 0 = Y 1 then ⊤
  else ENNReal.ofReal (if ArcRates.PairTests Z Y then sInf (SlopeForms.squareValues Z Y) else 0)

def binaryValue (k₀ : ℕ) : ℝ≥0∞ :=
  if ¬ HasMeet Z then squareValue Z Y
  else if LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin then
    if LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin then
      if LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin then
        min (gridValue hz hy u v k₀)
        (gridValue (reverse_state hz) (reverse_state hy) u' v' k₀) else 0
    else if LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin then
      gridValue hz hy u v k₀ else 0
  else if LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin then
    if LinearMap.range (Y 1).mulVecLin ≤ LinearMap.range (Y 0).mulVecLin then
      gridValue (reverse_state hz) (reverse_state hy) u' v' k₀ else 0
  else ArcRates.pairValue hz hy u v

include hz hy

theorem pin_square_rate (no : ¬ HasMeet Z) :
    asymptoticRateOf (plainBlocks Z Y) = squareValue Z Y := by
  obtain ⟨x⟩ := charts_exist Z
  obtain ⟨y⟩ := charts_exist Y
  have p : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin :=
    fun h => no (base_meet hz h)
  have q : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin := by
    intro h
    obtain ⟨w,ne,a,b⟩ := base_meet (reverse_state hz) h
    exact no ⟨w,ne,b,a⟩
  rw [(ArcRates.binary_result hz hy p q x y).1,ArcRates.pairValue,ArcRates.finiteValue,
    ArcRates.void_ratios hz hy no x y]
  rfl

theorem pin_binary_cases (k₀ : ℕ) {P : ℝ≥0∞ → Prop}
    (plain : P (asymptoticRateOf (plainBlocks Z Y)))
    (joint : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin →
      LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin →
      P (min (gridValue hz hy u v k₀)
        (gridValue (reverse_state hz) (reverse_state hy) u' v' k₀))) :
    P (binaryValue hz hy u v u' v' k₀) := by
  unfold binaryValue
  split
  next no => rwa [← pin_square_rate hz hy no]
  split
  next a =>
    split
    next b =>
      split
      next c => exact joint (le_antisymm a b) c
      next c =>
        have t := ArcRates.pair_failed hz hy
          (fun p => c (le_antisymm (p.2.1 0 1 a) (p.2.1 1 0 b)))
        rwa [← t.2.1]
    next b =>
      split
      next c => rwa [← single_pin_rate hz hy c u v (lt_of_le_not_ge a b) k₀]
      next c => rwa [← (ArcRates.pair_failed hz hy (fun p => c (p.2.1 0 1 a))).2.1]
  next a =>
    split
    next b =>
      split
      next c =>
        rwa [← single_pin_rate (reverse_state hz) (reverse_state hy) c u' v'
          (lt_of_le_not_ge b a) k₀,reverse_blocks]
      next c => rwa [← (ArcRates.pair_failed hz hy (fun p => c (p.2.1 1 0 b))).2.1]
    next b => rwa [← (ArcRates.binary_result hz hy a b u v).1]

theorem pin_binary_upper (k₀ : ℕ) :
    asymptoticRateOf (plainBlocks Z Y) ≤ binaryValue hz hy u v u' v' k₀ :=
  pin_binary_cases hz hy u v u' v' k₀ (P := (asymptoticRateOf (plainBlocks Z Y) ≤ ·))
    le_rfl (fun e f => pin_joint_upper hz hy e f u v u' v' k₀)

theorem pin_binary_rate (k₀ : ℕ)
    (criterion : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin →
      LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin → PinCriterion Z Y) :
    asymptoticRateOf (plainBlocks Z Y) = binaryValue hz hy u v u' v' k₀ :=
  pin_binary_cases hz hy u v u' v' k₀ (P := (asymptoticRateOf (plainBlocks Z Y) = ·))
    rfl (fun e f => single_pin_joint_rate hz hy e f u v u' v' k₀ (criterion e f))

theorem pin_binary_result (k₀ : ℕ)
    (criterion : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin →
      LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin → PinCriterion Z Y) :
    asymptoticRateOf (plainBlocks Z Y) = binaryValue hz hy u v u' v' k₀ ∧
    asymptoticRateOf (overlapBlocks Z Y) = binaryValue hz hy u v u' v' k₀ ∧
    ∀ R : ℝ, (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z Y) r) ↔
      ENNReal.ofReal R ≤ binaryValue hz hy u v u' v' k₀ := by
  have t := pin_binary_rate hz hy u v u' v' k₀ criterion
  refine ⟨t,(ArcRates.overlap_rate hz hy).trans t,fun R => ?_⟩
  rw [← t, pin_floor_iff (plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2))]

end PinnedRates
#print axioms PinnedRates.squareValue
#print axioms PinnedRates.binaryValue
#print axioms PinnedRates.pin_square_rate
#print axioms PinnedRates.pin_binary_cases
#print axioms PinnedRates.pin_binary_upper
#print axioms PinnedRates.pin_binary_rate
#print axioms PinnedRates.pin_binary_result