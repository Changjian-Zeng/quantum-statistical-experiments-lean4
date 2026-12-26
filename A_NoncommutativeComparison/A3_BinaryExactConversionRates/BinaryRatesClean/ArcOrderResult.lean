import StrictReject
import CompactAnchor
import EqualCut
import GrowthSeparation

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

def sharpTests (Z : Fin 2 → Sq I) (B : Fin 2 → Sq O) : Set ℝ :=
  {x | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = (b:ℝ)/a ∧ ∀ k : ℕ, 0 < k →
    SharpReject (WordFixed.compressed Z (a*k)) (WordFixed.compressed B (b*k)) (fun _ => 1)}

include hz hy

theorem sharp_eq : sharpTests Z B = blockTests Z B := by
  rw [← compressed_eq hz hy]
  ext x
  unfold sharpTests compressedTests
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun k => forall_congr' fun _ => ?_
  exact sharp_iff ((word_exact Z (a*k)).2.2 hz) ((word_exact B (b*k)).2.2 hy)
    (fun _ => zero_le_one)

theorem sharp_criterion :
    StrictAt Z B R ↔ R ∈ lowerBounds (sharpTests Z B) := by
  rw [sharp_eq hz hy,block_criterion hz hy]

theorem sharp_optimum :
    (sharpTests Z B = ∅ ↔ ∀ r : ℝ, 0 ≤ r → EventuallyFloor (plainBlocks Z B) r) ∧
    ((sharpTests Z B).Nonempty →
      let P := sInf (sharpTests Z B)
      IsLUB (blockSlopes (plainBlocks Z B)) P ∧ IsLUB (eventualRates (plainBlocks Z B)) P ∧
        Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 P) ∧ StrictAt Z B P) := by
  rw [sharp_eq hz hy]
  exact ⟨block_unbounded hz hy,fun c => block_optimum hz hy ((block_test_cap hz hy).mp c)⟩

theorem proper_strict_tests (u : Charts Z) (v : Charts B)
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B) :
    (∀ R : ℝ, 0 ≤ R → R ∈ lowerBounds (properValues u v hz hy) → StrictAt Z B R) ↔
      ∀ a b : ℕ, 0 < a → 0 < b → CompactAnchorTest Z B a b →
        ∃ x ∈ properValues u v hz hy, x < (b:ℝ)/a := by
  simp only [compact_anchor hz hy t]
  exact growth_strict hz hy h t u v

theorem rate_agrees (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hm : HasMeet B) (u : Charts Z) (v : Charts B) (ne : B 0 ≠ B 1) :
    sInf (sharpTests Z B) = sInf (wideValues u v hz hy) ∧
    sInf (sharpTests Z B) = sInf (allRatios u v hz hy) := by
  rw [sharp_eq hz hy,wide_infimum hz hy hnz hny h₀ h₁ hm u v ne]
  have e := (real_optimum hz hy hnz hny ne).1.unique
    (ratio_optimum hz hy hnz hny h₀ h₁ hm u v ne).1
  exact ⟨e,e⟩

theorem proper_agrees
    (h : LinearMap.range (Z 0).mulVecLin < LinearMap.range (Z 1).mulVecLin)
    (t : HasAnchor B) (ne : B 0 ≠ B 1) :
    sInf (sharpTests Z B) = sInf (growthValues Z B) := by
  rw [sharp_eq hz hy]
  exact (real_optimum hz hy (anchor_overlap hz h.le) (anchor_overlap hy t) ne).1.unique
    (growth_optimum hz hy h t ne).1

end ArcOrder
#print axioms ArcOrder.sharpTests
#print axioms ArcOrder.sharp_eq
#print axioms ArcOrder.sharp_criterion
#print axioms ArcOrder.sharp_optimum
#print axioms ArcOrder.proper_strict_tests
#print axioms ArcOrder.rate_agrees
#print axioms ArcOrder.proper_agrees
