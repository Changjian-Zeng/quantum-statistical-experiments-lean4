import BlockArc
import ClosedRates
import RateClosure
import ArcValues
import SquarePositive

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

theorem phase_required (n m : ℕ) (hn : 0 < n) (e : plainBlocks Z B n m) :
    PhaseBound hz hy ((m:ℝ)/n) :=
  block_phase hz hy hnz hny hm _ ⟨n,m,hn,e,rfl⟩

theorem phase_at_zero : PhaseBound hz hy 0 := by
  have h := plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2)
  simpa using phase_required hz hy hnz hny hm 1 0 one_pos (h.empty 1)

theorem phase_at_floor (nn : 0 ≤ R) (e : EventuallyFloor (plainBlocks Z B) R) :
    PhaseBound hz hy R :=
  phase_eventual hm (block_phase hz hy hnz hny hm) e nn

def allRatios (u : Charts Z) (v : Charts B) (hz : ∀ i, IsQuantumState (Z i))
    (hy : ∀ i, IsQuantumState (B i)) := squareValues Z B ∪ directValues u v hz hy

theorem ratio_criterion (u : Charts Z) (v : Charts B) (nn : 0 ≤ R) :
    PhaseBound hz hy R ↔ R ∈ lowerBounds (allRatios u v hz hy) := by
  rw [direct_guard hm u v]
  constructor
  · rintro ⟨h,t⟩ x (a|b)
    · exact square_lower h a
    · exact direct_lower t b
  · intro h
    have z := ((direct_guard hm u v).mp (phase_at_zero hz hy hnz hny hm)).2
    exact ⟨square_of_lower hz hnz nn (fun _ p => h (Or.inl p)),
      direct_of_lower nn z (fun _ p => h (Or.inr p))⟩

theorem ratio_floor (u : Charts Z) (v : Charts B) (ne : B 0 ≠ B 1) :
    0 ≤ sInf (allRatios u v hz hy) ∧
      PhaseBound hz hy (sInf (allRatios u v hz hy)) := by
  have p := (ratio_criterion hz hy hnz hny hm u v le_rfl).mp (phase_at_zero hz hy hnz hny hm)
  have e : (allRatios u v hz hy).Nonempty := (square_nonempty Z hy hny ne).mono subset_union_left
  have nn := le_csInf e p
  exact ⟨nn,(ratio_criterion hz hy hnz hny hm u v nn).mpr (fun _ a => csInf_le ⟨0,p⟩ a)⟩

variable [Nonempty O]
include h₀ h₁

theorem strict_criterion (u : Charts Z) (v : Charts B) (nn : 0 ≤ R) :
    (∀ r : ℝ, 0 ≤ r → r < R → EventuallyFloor (plainBlocks Z B) r) ↔
    SquareRate Z B R ∧ (Nonempty u.F → DirectRows u v hz hy R) := by
  rw [← direct_guard hm u v]
  exact ⟨phase_strict hm (block_phase hz hy hnz hny hm) nn,
    fun p _ => rate_from_phase hz hy hnz hny h₀ h₁ hm p⟩

end ArcOrder
#print axioms ArcOrder.phase_required
#print axioms ArcOrder.phase_at_zero
#print axioms ArcOrder.phase_at_floor
#print axioms ArcOrder.allRatios
#print axioms ArcOrder.ratio_criterion
#print axioms ArcOrder.ratio_floor
#print axioms ArcOrder.strict_criterion
