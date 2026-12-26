import AuxiliaryLimit

noncomputable section
namespace ArcRates
open SlopeForms ArcForms CircleRead JointGrid QuantumCommon Matrix BlockDiagMemory QCert WordFixed Filter Topology
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1700000

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {ρ σ : Sq G} {d R : ℝ}

variable (hz : ∀ i, IsQuantumState (Z i))
    (hr : IsQuantumState ρ) (hs : IsQuantumState σ)
include hz hr hs

theorem weak_equivalent : weakAux Z ρ σ ↔ weakPlain Z ρ σ := by
  refine ⟨?_,critical_aux hz hr hs⟩
  intro p
  have a := (weak_overlap_iff hr hs (corrects_all hr hs) Z 1 1).mp
    ((wideTrace_overlap hr hs Z 1 1).mp p)
  apply (critical_inner hz hr hs).mpr
  intro d hd r nn lt
  exact overlap_cancel hz (mixed_state hr hs hd) (a d hd) one_pos r nn (by simpa using lt)

theorem weak_comparison :
    (weakPlain Z ρ σ ↔ weakAux Z ρ σ) ∧
    (weakPlain Z ρ σ ↔ 1 ≤ weakValue Z ρ σ) ∧
    (weakPlain Z ρ σ ↔ ∀ d : Set.Ioo (0:ℝ) 1,
      1 < CatalystCenterPetz.asymptoticRateOf (plainBlocks Z (mixedTarget ρ σ d.val))) :=
  ⟨(weak_equivalent hz hr hs).symm,critical_value hz hr hs,critical_strict hz hr hs⟩

theorem weak_tests
    (hnz : Z 0 * Z 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin) :
    weakAux Z ρ σ ↔ mixTests hz hr hs 1 :=
  (weak_equivalent hz hr hs).trans (critical_tests hz hr hs hnz h₀ h₁)

end ArcRates
#print axioms ArcRates.weak_equivalent
#print axioms ArcRates.weak_comparison
#print axioms ArcRates.weak_tests
