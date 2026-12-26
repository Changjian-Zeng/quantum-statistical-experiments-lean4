import LowerTables
import TwinAnchor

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

variable (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hm : HasMeet B)
include hz hy hnz hny hm

def wideValues (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) := squareValues Z B ∪ lowerValues u v hz hy

omit hnz hny hm in
theorem lower_closed (u : Charts Z) (v : Charts B) [Nonempty v.F]
    (g : R ∈ closure (blockSlopes (plainBlocks Z B))) :
    R ∈ lowerBounds (lowerValues u v hz hy) := by
  intro x a
  exact closure_minimal (t := Iic x) (fun _ b => lower_bound hz hy u v b a) isClosed_Iic g

theorem wide_closed (u : Charts Z) (v : Charts B)
    (g : R ∈ closure (blockSlopes (plainBlocks Z B))) :
    R ∈ lowerBounds (wideValues u v hz hy) := by
  have : Nonempty v.F := v.nonempty hm
  rintro x (h|h)
  · exact square_lower (square_limit hz hy hnz hny g) h
  · exact lower_closed hz hy u v g h

include h₀ h₁

theorem wide_iff (u : Charts Z) (v : Charts B) (nn : 0 ≤ R) :
    PhaseBound hz hy R ↔ R ∈ lowerBounds (wideValues u v hz hy) := by
  constructor
  · intro p
    apply wide_closed hz hy hnz hny hm u v
    rw [(phase_closures hz hy hnz hny h₀ h₁ hm).1]
    exact ⟨nn,p⟩
  · intro h
    apply (ratio_criterion hz hy hnz hny hm u v nn).mpr
    rintro x (p|p)
    · exact h (Or.inl p)
    · exact h (Or.inr (lower_subset hz hy u v p))

theorem wide_infimum (u : Charts Z) (v : Charts B) (ne : B 0 ≠ B 1) :
    sInf (wideValues u v hz hy) = sInf (allRatios u v hz hy) := by
  have e : (wideValues u v hz hy).Nonempty := (square_nonempty Z hy hny ne).mono subset_union_left
  have f : (allRatios u v hz hy).Nonempty := (square_nonempty Z hy hny ne).mono subset_union_left
  have z := (wide_iff hz hy hnz hny h₀ h₁ hm u v le_rfl).mp (phase_at_zero hz hy hnz hny hm)
  obtain ⟨a,b⟩ := ratio_floor hz hy hnz hny hm u v ne
  apply le_antisymm _ (le_csInf e ((wide_iff hz hy hnz hny h₀ h₁ hm u v a).mp b))
  refine le_csInf f (fun x h => csInf_le ⟨0,z⟩ ?_)
  rcases h with g|g
  · exact Or.inl g
  · exact Or.inr (lower_subset hz hy u v g)

theorem wide_optimum (u : Charts Z) (v : Charts B) (ne : B 0 ≠ B 1) :
    let P := sInf (wideValues u v hz hy)
    IsLUB (blockSlopes (plainBlocks Z B)) P ∧ IsLUB (eventualRates (plainBlocks Z B)) P ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 P) ∧
      ∀ r : ℝ, 0 ≤ r → r < P → EventuallyFloor (plainBlocks Z B) r := by
  rw [wide_infimum hz hy hnz hny h₀ h₁ hm u v ne]
  exact ratio_optimum hz hy hnz hny h₀ h₁ hm u v ne

end ArcOrder
#print axioms ArcOrder.wideValues
#print axioms ArcOrder.lower_closed
#print axioms ArcOrder.wide_closed
#print axioms ArcOrder.wide_iff
#print axioms ArcOrder.wide_infimum
#print axioms ArcOrder.wide_optimum
