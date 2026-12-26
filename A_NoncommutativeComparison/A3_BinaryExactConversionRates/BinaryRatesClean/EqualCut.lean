import FlaggedRates
import EqualTables
import BlockOptimum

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

theorem cut_by_blocks (U : Set ℝ) :
    (∀ R : ℝ, 0 ≤ R → R ∈ lowerBounds U → StrictAt Z B R) ↔
      ∀ x ∈ blockTests Z B, ∀ y : ℝ, x < y → ∃ u ∈ U, u < y :=
  cut_test (fun _ => block_criterion hz hy) U

theorem equal_ceiling (u : Charts Z) (v : Charts B) (u' : Charts (swapPair Z))
    (v' : Charts (swapPair B))
    (h : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
    (ne : B 0 ≠ B 1) :
    sInf (blockTests Z B) ≤ sInf (equalValues u v u' v' hz hy) ∧
      sInf (blockTests Z B) ∈ lowerBounds (twinValues Z B) := by
  have a := anchor_overlap hz h.le
  have b := anchor_overlap hy t.le
  have f := (real_optimum hz hy a b ne).2.2.2
  have j := (block_test_cap hz hy).mpr (square_cap hz hy a b ne)
  have z : 0 ≤ sInf (blockTests Z B) := le_csInf j
    ((block_criterion hz hy).mp (fun _ hr lt => (lt.not_ge hr).elim))
  exact ⟨le_csInf (equal_nonempty hz hy u v u' v' t ne)
    (equal_closed hz hy u v u' v' h t ((strict_closure hz hy z).mp f)),twin_lower hz hy t f⟩

theorem equal_gap (u : Charts Z) (v : Charts B) (u' : Charts (swapPair Z))
    (v' : Charts (swapPair B))
    (h : LinearMap.range (Z 0).mulVecLin = LinearMap.range (Z 1).mulVecLin)
    (t : LinearMap.range (B 0).mulVecLin = LinearMap.range (B 1).mulVecLin)
    (ne : B 0 ≠ B 1) :
    sInf (blockTests Z B) = sInf (equalValues u v u' v' hz hy) ↔
      ∀ x ∈ blockTests Z B, ∀ y : ℝ, x < y → ∃ t ∈ equalValues u v u' v' hz hy, t < y := by
  have j := equal_nonempty hz hy u v u' v' t ne
  have e := (block_test_cap hz hy).mpr
    (square_cap hz hy (anchor_overlap hz h.le) (anchor_overlap hy t.le) ne)
  have z := (block_criterion hz hy (R := 0)).mp (fun _ hr lt => (lt.not_ge hr).elim)
  have w := equal_closed hz hy u v u' v' h t
    ((strict_closure hz hy le_rfl).mp (fun _ hr lt => (lt.not_ge hr).elim))
  rw [← cut_by_blocks hz hy]
  constructor
  · intro p R _ d
    have g := le_csInf j d
    rw [← p] at g
    exact (block_criterion hz hy).mpr (fun _ r => g.trans (csInf_le ⟨0,z⟩ r))
  intro p
  exact le_antisymm (equal_ceiling hz hy u v u' v' h t ne).1
    (le_csInf e ((block_criterion hz hy).mp
      (p _ (le_csInf j w) (fun _ r => csInf_le ⟨0,w⟩ r))))

end ArcOrder
#print axioms ArcOrder.cut_by_blocks
#print axioms ArcOrder.equal_ceiling
#print axioms ArcOrder.equal_gap
