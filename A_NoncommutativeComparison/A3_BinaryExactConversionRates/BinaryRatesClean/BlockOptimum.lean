import BlockReject
import OrderCut
import AnchorFinite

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

include hz hy

theorem block_test_cap : (blockTests Z B).Nonempty ↔ BddAbove (blockSlopes (plainBlocks Z B)) :=
  cut_cap hz hy (fun _ => block_criterion hz hy)

theorem block_unbounded : blockTests Z B = ∅ ↔
    ∀ r : ℝ, 0 ≤ r → EventuallyFloor (plainBlocks Z B) r := by
  constructor
  · intro e r hr
    have s := (block_criterion hz hy (R := r+1)).mpr (by simp [e])
    exact s r hr (by linarith)
  intro h
  apply Set.eq_empty_of_forall_notMem
  intro x g
  have f : StrictAt Z B (x+1) := fun r hr _ => h r hr
  exact (lt_add_one x).not_ge ((block_criterion hz hy).mp f g)

theorem block_optimum (c : BddAbove (blockSlopes (plainBlocks Z B))) :
    let P := sInf (blockTests Z B)
    IsLUB (blockSlopes (plainBlocks Z B)) P ∧ IsLUB (eventualRates (plainBlocks Z B)) P ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 P) ∧ StrictAt Z B P :=
  cut_optimum hz hy (fun _ => block_criterion hz hy) c

theorem real_optimum (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) (ne : B 0 ≠ B 1) :
    let P := sInf (blockTests Z B)
    IsLUB (blockSlopes (plainBlocks Z B)) P ∧ IsLUB (eventualRates (plainBlocks Z B)) P ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 P) ∧ StrictAt Z B P :=
  block_optimum hz hy (square_cap hz hy hnz hny ne)

theorem block_closures (nn : 0 ≤ R) :
    (R ∈ closure (blockSlopes (plainBlocks Z B)) ↔ R ∈ lowerBounds (blockTests Z B)) ∧
    (R ∈ closure (eventualRates (plainBlocks Z B)) ↔ R ∈ lowerBounds (blockTests Z B)) :=
  ⟨(strict_closure hz hy nn).symm.trans (block_criterion hz hy),
    (strict_eventual hz hy nn).symm.trans (block_criterion hz hy)⟩

end ArcOrder
#print axioms ArcOrder.block_test_cap
#print axioms ArcOrder.block_unbounded
#print axioms ArcOrder.block_optimum
#print axioms ArcOrder.real_optimum
#print axioms ArcOrder.block_closures
