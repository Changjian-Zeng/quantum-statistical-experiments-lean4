import BinaryResult
import ArcOrderResult

noncomputable section
namespace ArcOrder
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open CircleRead ArcForms PeakForms SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J]
  {Z : Fin 2 → Sq I} {B : Fin 2 → Sq O}

variable (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    {R : ℝ}

open CatalystCenterPetz ArcRates
open scoped Classical

def sharpValue (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) : ℝ≥0∞ :=
  if Z 0 * Z 1 = 0 ∨ B 0 = B 1 then ⊤ else ENNReal.ofReal (sInf (sharpTests Z B))

include hz hy

theorem sharp_finite (hnz : Z 0 * Z 1 ≠ 0) (ne : B 0 ≠ B 1) :
    optimumAt Z B (sInf (sharpTests Z B)) := by
  rw [sharp_eq hz hy]
  exact block_optimum hz hy (finite_blocks hz hy hnz ne)

theorem sharp_rate :
    asymptoticRateOf (plainBlocks Z B) = sharpValue Z B := by
  unfold sharpValue
  split
  next h => exact (free_rate hz hy h).2
  next h =>
    obtain ⟨a,b⟩ := not_or.mp h
    exact extended_of_limit (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
      (sharp_finite hz hy a b).2.1

theorem sharp_binary :
    asymptoticRateOf (plainBlocks Z B) = sharpValue Z B ∧
    asymptoticRateOf (overlapBlocks Z B) = sharpValue Z B ∧
    (Z 0 * Z 1 ≠ 0 → B 0 ≠ B 1 → optimumAt Z B (sInf (sharpTests Z B))) :=
  ⟨sharp_rate hz hy,(overlap_rate hz hy).trans (sharp_rate hz hy),sharp_finite hz hy⟩

theorem sharp_pair
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (u : Charts Z) (v : Charts B) :
    sharpValue Z B = pairValue hz hy u v :=
  (sharp_rate hz hy).symm.trans (binary_result hz hy h₀ h₁ u v).1

omit hy in
theorem sharp_nested {ρ σ : Sq O} (hr : IsQuantumState ρ) (hs : IsQuantumState σ) :
    weakValue Z ρ σ = ⨅ d : Set.Ioo (0:ℝ) 1, ⨆ e : Set.Ioo (0:ℝ) 1,
      sharpValue (mixedTarget (Z 0) (Z 1) e.val) (mixedTarget ρ σ d.val) := by
  rw [weak_value_nested hz hr hs]
  apply iInf_congr
  intro d
  apply iSup_congr
  intro e
  exact sharp_rate (mixed_state (hz 0) (hz 1) e.property) (mixed_state hr hs d.property)

omit hy in
theorem sharp_plain {ρ σ : Sq O} (hr : IsQuantumState ρ) (hs : IsQuantumState σ) :
    weakPlain Z ρ σ ↔ ∀ d : Set.Ioo (0:ℝ) 1,
      1 < sharpValue Z (mixedTarget ρ σ d.val) := by
  rw [(weak_comparison hz hr hs).2.2]
  apply forall_congr'
  intro d
  rw [sharp_rate hz (mixed_state hr hs d.property)]

omit hy in
theorem sharp_weak {ρ σ : Sq O} (hr : IsQuantumState ρ) (hs : IsQuantumState σ) :
    weakAux Z ρ σ ↔
      1 ≤ ⨅ d : Set.Ioo (0:ℝ) 1, ⨆ e : Set.Ioo (0:ℝ) 1,
        sharpValue (mixedTarget (Z 0) (Z 1) e.val) (mixedTarget ρ σ d.val) := by
  rw [weak_equivalent hz hr hs, (weak_comparison hz hr hs).2.1, sharp_nested hz hr hs]

end ArcOrder
#print axioms ArcOrder.sharpValue
#print axioms ArcOrder.sharp_finite
#print axioms ArcOrder.sharp_rate
#print axioms ArcOrder.sharp_binary
#print axioms ArcOrder.sharp_pair
#print axioms ArcOrder.sharp_nested
#print axioms ArcOrder.sharp_plain
#print axioms ArcOrder.sharp_weak
