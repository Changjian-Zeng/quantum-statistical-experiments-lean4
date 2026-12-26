import PhaseRate
import SquareValues
import SquareNecessary
import StrictLimit
noncomputable section
namespace SlopeForms
open DiskForms
open TargetForms SphereCalculus SphereMoments CircleLimits
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {R r : ℝ}

theorem square_bound (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0) (h : SharpSquare Z B R) :
    R ∈ upperBounds (blockSlopes (plainBlocks Z B)) :=
  fun x hx => le_of_not_gt fun lt => h x lt (square_necessary hz hy hnz hny hx)

variable [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (hm : HasMeet B)

include hnz hny h₀ h₁ hm

include hz hy

theorem exact_of_phase (r : 0 ≤ R) (t : SharpSquare Z B R) (p : PhaseBound hz hy R) :
    IsLUB (blockSlopes (plainBlocks Z B)) R ∧ IsLUB (eventualRates (plainBlocks Z B)) R ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 R) :=
  strict_limit (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
    r (square_bound hz hy hnz hny t)
    (fun _ => rate_from_phase hz hy hnz hny h₀ h₁ hm p)

theorem exact_of_inner_phase (r : 0 ≤ R) (t : SharpSquare Z B R)
    (p : ∀ x : ℝ, 0 < x → x < R → PhaseBound hz hy x) :
    IsLUB (blockSlopes (plainBlocks Z B)) R ∧ IsLUB (eventualRates (plainBlocks Z B)) R ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 R) :=
  strict_limit (plain_stable Z B (fun i => (hz i).2) (fun i => (hy i).2))
    r (square_bound hz hy hnz hny t)
    (fun _ => rate_from_inner_phase hz hy hnz hny h₀ h₁ hm p)

theorem exact_of_square (ne : (squareValues Z B).Nonempty)
    (u : Charts Z) (v : Charts B)
    (p : Nonempty u.F → PhaseTests u v hz hy (sInf (squareValues Z B))) :
    IsLUB (blockSlopes (plainBlocks Z B)) (sInf (squareValues Z B)) ∧ IsLUB (eventualRates (plainBlocks Z B)) (sInf (squareValues Z B)) ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 (sInf (squareValues Z B))) := by
  obtain ⟨nn,sq,t⟩ := square_infimum hz hnz ne
  exact exact_of_phase hz hy hnz hny h₀ h₁ hm nn t ⟨sq,u,v,p⟩

theorem exact_empty (u : Charts Z) [IsEmpty u.F] (ne : (squareValues Z B).Nonempty) :
    IsLUB (blockSlopes (plainBlocks Z B)) (sInf (squareValues Z B)) ∧ IsLUB (eventualRates (plainBlocks Z B)) (sInf (squareValues Z B)) ∧
      Tendsto (QRate.best (plainBlocks Z B)) atTop (𝓝 (sInf (squareValues Z B))) := by
  obtain ⟨v⟩ := charts_exist B
  exact exact_of_square hz hy hnz hny h₀ h₁ hm ne u v
    (fun n => (not_nonempty_iff.mpr ‹IsEmpty u.F› n).elim)

theorem all_empty (u : Charts Z) [IsEmpty u.F] (z : squareValues Z B = ∅) (r : ℝ)
    (hr : 0 ≤ r) : EventuallyFloor (plainBlocks Z B) r := by
  have sq := square_of_lower (B:=B) hz hnz (add_nonneg hr zero_le_one)
    (by simp [z])
  exact rate_empty hz hy hnz hny h₀ h₁ sq hm u hr (lt_add_one _)

end SlopeForms
#print axioms SlopeForms.square_bound
#print axioms SlopeForms.exact_of_phase
#print axioms SlopeForms.exact_of_inner_phase
#print axioms SlopeForms.exact_of_square
#print axioms SlopeForms.exact_empty
#print axioms SlopeForms.all_empty
