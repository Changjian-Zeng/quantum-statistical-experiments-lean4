import ArcIntervals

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

include h₀ h₁

theorem phase_closures :
    closure (blockSlopes (plainBlocks Z B)) = {r : ℝ | 0 ≤ r ∧ PhaseBound hz hy r} ∧
    closure (eventualRates (plainBlocks Z B)) = {r : ℝ | 0 ≤ r ∧ PhaseBound hz hy r} := by
  have : Nonempty O := by
    by_contra! e
    have a := (hy 0).2
    simp [Matrix.trace] at a
  have h := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  have k := block_phase hz hy hnz hny hm
  have lower (t : ℝ) (p : PhaseBound hz hy t) :
      ∀ r : ℝ, 0 ≤ r → r < t → EventuallyFloor (plainBlocks Z B) r :=
    fun _ => rate_from_phase hz hy hnz hny h₀ h₁ hm p
  exact ⟨closed_blocks h (bound_closed hm) k lower,closed_eventual h (bound_closed hm) k lower⟩

theorem ratio_optimum (u : Charts Z) (v : Charts B) (ne : B 0 ≠ B 1) :
    let P := sInf (allRatios u v hz hy)
    IsLUB (blockSlopes (plainBlocks Z B)) P ∧ IsLUB (eventualRates (plainBlocks Z B)) P ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 P) ∧
      ∀ r : ℝ, 0 ≤ r → r < P → EventuallyFloor (plainBlocks Z B) r := by
  have : Nonempty O := by
    by_contra! e
    have a := (hy 0).2
    simp [Matrix.trace] at a
  let P := sInf (allRatios u v hz hy)
  obtain ⟨nn,p⟩ := ratio_floor hz hy hnz hny hm u v ne
  have lower : ∀ r : ℝ, 0 ≤ r → r < P → EventuallyFloor (plainBlocks Z B) r :=
    fun _ => rate_from_phase hz hy hnz hny h₀ h₁ hm p
  have e : (allRatios u v hz hy).Nonempty := (square_nonempty Z hy hny ne).mono subset_union_left
  have b : P ∈ upperBounds (blockSlopes (plainBlocks Z B)) := by
    rintro _ ⟨n,m,hn,f,rfl⟩
    have w := phase_required hz hy hnz hny hm n m hn f
    have r : 0 ≤ (m:ℝ) / n := by positivity
    exact le_csInf e ((ratio_criterion hz hy hnz hny hm u v r).mp w)
  obtain ⟨x,y,z⟩ := strict_limit
    (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)) nn b lower
  exact ⟨x,y,z,lower⟩

end ArcOrder
#print axioms ArcOrder.phase_closures
#print axioms ArcOrder.ratio_optimum
