import BinaryPinGrid
import SinglePinOptimum

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon BlockDiagMemory QCert WordFixed AnchorLift
open CatalystCenterPetz (asymptoticRateOf)
open scoped ENNReal
set_option maxHeartbeats 1800000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {Y : Fin 2 → Sq G}
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (Y i))
include hz hy

theorem binary_optimum : BinaryOptimum Z Y (quantumValue hz hy) :=
  pin_quantum_optimum hz hy (joint_criterion hz hy)

theorem binary_independent (u : Charts Z) (v : Charts Y)
    (u' : Charts (reverseRows Z)) (v' : Charts (reverseRows Y)) (k₀ : ℕ) :
    binaryValue hz hy u v u' v' k₀ = quantumValue hz hy :=
  pin_independent hz hy u v u' v' k₀ (joint_criterion hz hy)

theorem binary_rate (u : Charts Z) (v : Charts Y)
    (u' : Charts (reverseRows Z)) (v' : Charts (reverseRows Y)) (k₀ : ℕ) :
    asymptoticRateOf (plainBlocks Z Y) = binaryValue hz hy u v u' v' k₀ ∧
    asymptoticRateOf (overlapBlocks Z Y) = binaryValue hz hy u v u' v' k₀ ∧
    ∀ R : ℝ, (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z Y) r) ↔
      ENNReal.ofReal R ≤ binaryValue hz hy u v u' v' k₀ :=
  pin_binary_result hz hy u v u' v' k₀ (joint_criterion hz hy)

theorem binary_physical :
    asymptoticRateOf (plainBlocks Z Y) = quantumValue hz hy ∧
    asymptoticRateOf (overlapBlocks Z Y) = quantumValue hz hy ∧
    ∀ R : ℝ, (∀ r : ℝ, 0 ≤ r → r < R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Φ : CPTPMap (Fin n → I) (Fin ⌊r * n⌋₊ → G), ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (Z i) n) = tensorPowerMat (Y i) ⌊r * n⌋₊) ↔
      ENNReal.ofReal R ≤ quantumValue hz hy := by
  have h := binary_optimum hz hy
  exact ⟨h.rate,h.auxiliary,h.exact⟩

theorem binary_below {r : ℝ} (hr : 0 ≤ r) (lt : ENNReal.ofReal r < quantumValue hz hy) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ Φ : CPTPMap (Fin n → I) (Fin ⌊r * n⌋₊ → G), ∀ i : Fin 2,
        Φ.apply (tensorPowerMat (Z i) n) = tensorPowerMat (Y i) ⌊r * n⌋₊ := by
  obtain ⟨x,a,b⟩ := exists_between lt
  have h := ENNReal.ofReal_toReal (b.trans_le le_top).ne
  apply ((binary_optimum hz hy).exact x.toReal).mpr (h.le.trans b.le) r hr
  exact lt_of_not_ge (fun q => a.not_ge (h.ge.trans (ENNReal.ofReal_le_ofReal q)))

end PinnedRates
#print axioms PinnedRates.binary_optimum
#print axioms PinnedRates.binary_independent
#print axioms PinnedRates.binary_rate
#print axioms PinnedRates.binary_physical
#print axioms PinnedRates.binary_below
