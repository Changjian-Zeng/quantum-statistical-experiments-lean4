import WeakComparison
import WeakMinimax

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

open CatalystCenterPetz

theorem weak_nested_test (hz : ∀ i, IsQuantumState (Z i))
    (hr : IsQuantumState ρ) (hs : IsQuantumState σ) :
    weakAux Z ρ σ ↔
      1 ≤ ⨅ d : Set.Ioo (0:ℝ) 1, ⨆ e : Set.Ioo (0:ℝ) 1,
        asymptoticRateOf (plainBlocks (mixedTarget (Z 0) (Z 1) e.val) (mixedTarget ρ σ d.val)) := by
  rw [weak_equivalent hz hr hs,critical_value hz hr hs,weak_value_nested hz hr hs]

theorem binary_result (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (u : Charts Z) (v : Charts B) :
    asymptoticRateOf (plainBlocks Z B) = pairValue hz hy u v ∧
    asymptoticRateOf (overlapBlocks Z B) = pairValue hz hy u v ∧
    (Z 0 * Z 1 ≠ 0 → B 0 ≠ B 1 → optimumAt Z B (finiteValue hz hy u v)) :=
  ⟨pair_rate hz hy h₀ h₁ u v,overlap_formula hz hy h₀ h₁ u v,
    fun hn ne => pair_optimum hz hy h₀ h₁ hn ne u v⟩

end ArcRates
#print axioms ArcRates.weak_nested_test
#print axioms ArcRates.binary_result
