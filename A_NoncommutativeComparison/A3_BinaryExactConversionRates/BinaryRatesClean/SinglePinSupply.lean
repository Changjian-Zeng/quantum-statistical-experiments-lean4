import SinglePinWitness
import PinnedChartDrop

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2400000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G} {k k₀ a b : ℕ} {r R : ℝ}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
    (hZ : LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (hY : LinearMap.range (Y 0).mulVecLin ≤ LinearMap.range (Y 1).mulVecLin)
    (u : Charts Z) (v : Charts Y)
include hz hy hZ hY

theorem single_pin_grid (test : GridBlock hz hy u v k₀ a b) :
    PinnedGrid (blockChart u a) (blockChart v b) k₀ := by
  apply plan_grid
  apply single_pin_plan (fcBlock_state hz a) (fcBlock_state hy b)
    (tensor_range_mono hZ a) (tensor_range_mono hY b)
  intro k ge hk
  exact (grid_upper hz hy u v hZ hY hk a b).mpr (test k ge hk)

theorem single_pin_zero (test : GridBlock hz hy u v k₀ a b) :
    fcLimit (fcBlock Z a) (fcBlock Y b) {0} = 0 := by
  rw [← reverse_limit]
  exact pinned_zero (fcBlock_state hz a) (fcBlock_state hy b)
    (tensor_range_mono hZ a) (tensor_range_mono hY b) (single_pin_grid hz hy hZ hY u v test)

theorem single_pin_unit (test : GridBound hz hy u v k₀ 1) :
    fcLimit Z Y {0} = 0 := by
  rw [← reverse_limit]
  apply pinned_zero hz hy hZ hY (u := u) (v := v) (k₀ := k₀)
  apply plan_grid
  apply single_pin_plan hz hy hZ hY
  intro k ge hk
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  have p := (single_power_iff (Below (weight k)) (shift (weight k))
    (chart_mass u hz hZ hk) (chart_mass v hy hY hk) 1 1).mpr
    (by intro z p; rw [Nat.cast_one, one_mul]; exact test k ge hk z p)
  rw [pow_one,pow_one] at p
  exact p

omit hZ in
theorem single_pin_nonpos (hk : 2 ≤ k) (z : ℝ × ℝ) (p : z ∈ gridPairs hz hy u v hk) :
    z.2 ≤ 0 := by
  let _ := nodes_finite hk
  let _ := packetRing (nodes_open hk)
  let _ := packetAlgebra (nodes_open hk)
  exact single_nonpos (pin_system (nodes_open hk) (nodes_positive hk))
    (chart_mass v hy hY hk) (below_tag.mpr (chart_drop v hy hY hk)) z p

omit hZ in
theorem single_pin_round (test : GridBound hz hy u v k₀ R) (le : (b : ℝ) ≤ R * a) :
    GridBlock hz hy u v k₀ a b := by
  intro k ge hk z p
  calc
    _ ≤ (a : ℝ) * (R * z.2) := mul_le_mul_of_nonneg_left (test k ge hk z p) (Nat.cast_nonneg _)
    _ = R * a * z.2 := by ring
    _ ≤ _ := mul_le_mul_of_nonpos_right le (single_pin_nonpos hz hy hY u v hk z p)

omit hZ in
theorem single_pin_strict (lt : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (test : GridBound hz hy u v k₀ R) (hr : 0 ≤ r) (l : r < R) :
    EventuallyFloor (plainBlocks Z Y) r := by
  obtain ⟨a,b,ha,hb,lo,hi⟩ := single_rational hr l
  have block := single_pin_round hz hy hY u v test hi.le
  exact pinned_strict hz hy hY lt ha hb (single_pin_grid hz hy lt.le hY u v block) hr lo


end PinnedRates
#print axioms PinnedRates.single_pin_grid
#print axioms PinnedRates.single_pin_zero
#print axioms PinnedRates.single_pin_unit
#print axioms PinnedRates.single_pin_nonpos
#print axioms PinnedRates.single_pin_round
#print axioms PinnedRates.single_pin_strict