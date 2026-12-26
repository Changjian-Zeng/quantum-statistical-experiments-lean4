import PinRevSpanFinal
import SinglePinOptimum

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge WordFixed AnchorLift
open AnchorRates Real Filter
open JointGrid (OpenPowers Packet Full blockChart)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 2000000

variable {L : Type} {w : L → ℝ} {X Y : Packet (Option L)}
    {n : ℕ} {s r t : ℝ}


open ArcOrder
open scoped ENNReal Classical
open CatalystCenterPetz (asymptoticRateOf)

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (u : Charts Z) (v : Charts B) (u' : Charts (swapPair Z)) (v' : Charts (swapPair B))

def tableBinaryValue : ℝ≥0∞ :=
  if ¬ HasMeet Z then squareValue Z B
  else if LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin then
    if LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin then
      if LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin then
        tableValue (equalValues u v u' v' hz hy) else 0
    else if LinearMap.range (B 0).mulVecLin ≤ LinearMap.range (B 1).mulVecLin then
      tableValue (properValues u v hz hy) else 0
  else if LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin then
    if LinearMap.range (B 1).mulVecLin ≤ LinearMap.range (B 0).mulVecLin then
      tableValue (properValues u' v' (swap_state hz) (swap_state hy)) else 0
  else ArcRates.pairValue hz hy u v

def tableQuantumValue : ℝ≥0∞ :=
  tableBinaryValue hz hy (Classical.choice (charts_exist Z)) (Classical.choice (charts_exist B))
    (Classical.choice (charts_exist (swapPair Z))) (Classical.choice (charts_exist (swapPair B)))

namespace Restoration

theorem table_binary_rate (cert : Restoration) :
    asymptoticRateOf (plainBlocks Z B) = tableBinaryValue hz hy u v u' v' := by
  unfold tableBinaryValue
  split
  next no => exact pin_square_rate hz hy no
  split
  next p =>
    split
    next q =>
      split
      next e => exact (cert.paired_optimum hz hy u v u' v' (le_antisymm p q) e).rate
      next e =>
        exact (ArcRates.pair_failed hz hy
          (fun a => e (le_antisymm (a.2.1 0 1 p) (a.2.1 1 0 q)))).2.1
    next q =>
      split
      next t => exact (cert.strict_optimum hz hy u v (lt_of_le_not_ge p q) t).rate
      next t => exact (ArcRates.pair_failed hz hy (fun a => t (a.2.1 0 1 p))).2.1
  next p =>
    split
    next q =>
      split
      next t =>
        have s : LinearMap.range (swapPair Z 0).mulVecLin < LinearMap.range (swapPair Z 1).mulVecLin := by
          simpa only [swapPair,Equiv.swap_apply_left,Equiv.swap_apply_right] using lt_of_le_not_ge q p
        have z := (cert.strict_optimum (swap_state hz) (swap_state hy) u' v' s (anchor_swap t)).rate
        rwa [swap_blocks] at z
      next t => exact (ArcRates.pair_failed hz hy (fun a => t (a.2.1 1 0 q))).2.1
    next q => exact (ArcRates.binary_result hz hy p q u v).1

theorem table_binary_optimum (cert : Restoration) :
    BinaryOptimum Z B (tableBinaryValue hz hy u v u' v') :=
  pin_optimum hz hy (cert.table_binary_rate hz hy u v u' v')

theorem table_quantum_optimum (cert : Restoration) :
    BinaryOptimum Z B (tableQuantumValue hz hy) :=
  cert.table_binary_optimum hz hy _ _ _ _

theorem table_independent (cert : Restoration) :
    tableBinaryValue hz hy u v u' v' = tableQuantumValue hz hy :=
  (cert.table_binary_rate hz hy u v u' v').symm.trans (cert.table_quantum_optimum hz hy).rate

theorem table_equals_grid (cert : Restoration) :
    tableQuantumValue hz hy = quantumValue hz hy :=
  (cert.table_quantum_optimum hz hy).rate.symm.trans (binary_optimum hz hy).rate

theorem table_mesh (cert : Restoration) (p : Charts (reverseRows Z))
    (q : Charts (reverseRows B)) (k₀ : ℕ) :
    tableBinaryValue hz hy u v u' v' = binaryValue hz hy u v p q k₀ :=
  (cert.table_binary_rate hz hy u v u' v').symm.trans (binary_rate hz hy u v p q k₀).1

theorem table_physical (cert : Restoration) :
    asymptoticRateOf (plainBlocks Z B) = tableQuantumValue hz hy ∧
    asymptoticRateOf (overlapBlocks Z B) = tableQuantumValue hz hy ∧
    ∀ R : ℝ, (∀ r : ℝ, 0 ≤ r → r < R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Φ : CPTPMap (Fin n → I) (Fin ⌊r * n⌋₊ → G), ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (Z i) n) = tensorPowerMat (B i) ⌊r * n⌋₊) ↔
      ENNReal.ofReal R ≤ tableQuantumValue hz hy := by
  have t := cert.table_quantum_optimum hz hy
  exact ⟨t.rate,t.auxiliary,t.exact⟩

theorem table_below (cert : Restoration) (hr : 0 ≤ r) (lt : ENNReal.ofReal r < tableQuantumValue hz hy) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Φ : CPTPMap (Fin n → I) (Fin ⌊r * n⌋₊ → G), ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (Z i) n) = tensorPowerMat (B i) ⌊r * n⌋₊ := by
  obtain ⟨x,a,b⟩ := exists_between lt
  have h := ENNReal.ofReal_toReal (b.trans_le le_top).ne
  apply ((cert.table_quantum_optimum hz hy).exact x.toReal).mpr (h.le.trans b.le) r hr
  exact lt_of_not_ge (fun q => a.not_ge (h.ge.trans (ENNReal.ofReal_le_ofReal q)))

end Restoration

end PinnedRates
#print axioms PinnedRates.tableBinaryValue
#print axioms PinnedRates.tableQuantumValue
#print axioms PinnedRates.Restoration.table_binary_rate
#print axioms PinnedRates.Restoration.table_binary_optimum
#print axioms PinnedRates.Restoration.table_quantum_optimum
#print axioms PinnedRates.Restoration.table_independent
#print axioms PinnedRates.Restoration.table_equals_grid
#print axioms PinnedRates.Restoration.table_mesh
#print axioms PinnedRates.Restoration.table_physical
#print axioms PinnedRates.Restoration.table_below