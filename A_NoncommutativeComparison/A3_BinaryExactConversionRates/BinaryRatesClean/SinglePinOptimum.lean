import SinglePinBinary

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

def quantumValue : ℝ≥0∞ :=
  binaryValue hz hy (Classical.choice (charts_exist Z)) (Classical.choice (charts_exist Y))
    (Classical.choice (charts_exist (reverseRows Z)))
    (Classical.choice (charts_exist (reverseRows Y))) 2

structure BinaryOptimum (Z : Fin 2 → Sq I) (Y : Fin 2 → Sq G) (V : ℝ≥0∞) : Prop where
  rate : asymptoticRateOf (plainBlocks Z Y) = V
  auxiliary : asymptoticRateOf (overlapBlocks Z Y) = V
  exact : ∀ R : ℝ, (∀ r : ℝ, 0 ≤ r → r < R → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ Φ : CPTPMap (Fin n → I) (Fin ⌊r * n⌋₊ → G), ∀ i,
      Φ.apply (tensorPowerMat (Z i) n) = tensorPowerMat (Y i) ⌊r * n⌋₊) ↔ ENNReal.ofReal R ≤ V
  zero : V = 0 ↔ ¬ ArcRates.PairTests Z Y
  infinite : V = ⊤ ↔ Z 0 * Z 1 = 0 ∨ Y 0 = Y 1
  finite : Z 0 * Z 1 ≠ 0 → Y 0 ≠ Y 1 → ArcRates.optimumAt Z Y V.toReal

include hz hy

theorem pin_bounded_optimum (hnz : Z 0 * Z 1 ≠ 0) (hne : Y 0 ≠ Y 1) :
    ArcRates.optimumAt Z Y (asymptoticRateOf (plainBlocks Z Y)).toReal := by
  have s := plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2)
  obtain ⟨a,b,c⟩ := ArcRates.finite_limit hz hy hnz hne
  have t := ArcRates.extended_of_limit s b
  have h : 0 ∈ eventualRates (plainBlocks Z Y) := by
    exact ⟨le_rfl, 0, fun n _ => by simpa using s.empty n⟩
  rw [t, ENNReal.toReal_ofReal (b.1 h)]
  exact ⟨a,b,c,(pin_floor_iff s).mp t.ge⟩

theorem pin_optimum {V : ℝ≥0∞} (h : asymptoticRateOf (plainBlocks Z Y) = V) :
    BinaryOptimum Z Y V := by
  subst V
  exact ⟨rfl,ArcRates.overlap_rate hz hy,
    fun R => (pin_floor_iff (R := R)
      (plain_stable Z Y (fun i => (hz i).2) (fun i => (hy i).2))).symm,
    ArcRates.rate_zero_iff hz hy,ArcRates.rate_top_iff hz hy,pin_bounded_optimum hz hy⟩

theorem pin_quantum_optimum
    (criterion : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin →
      LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin → PinCriterion Z Y) :
    BinaryOptimum Z Y (quantumValue hz hy) := by
  apply pin_optimum hz hy
  unfold quantumValue
  exact pin_binary_rate hz hy _ _ _ _ _ criterion

theorem pin_independent (k₀ : ℕ)
    (criterion : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin →
      LinearMap.range (Y 0).mulVecLin = LinearMap.range (Y 1).mulVecLin → PinCriterion Z Y) :
    binaryValue hz hy u v u' v' k₀ = quantumValue hz hy :=
  (pin_binary_rate hz hy u v u' v' k₀ criterion).symm.trans
    (pin_quantum_optimum hz hy criterion).rate

end PinnedRates
#print axioms PinnedRates.quantumValue
#print axioms PinnedRates.BinaryOptimum
#print axioms PinnedRates.pin_bounded_optimum
#print axioms PinnedRates.pin_optimum
#print axioms PinnedRates.pin_quantum_optimum
#print axioms PinnedRates.pin_independent