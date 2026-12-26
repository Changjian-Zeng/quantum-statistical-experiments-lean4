import ArcTransfer

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert


open SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r R : ℝ} {u : Charts Z} {v : Charts B}

theorem steps_iff [Nonempty u.F] [Nonempty v.F] {hz : ∀ i, IsQuantumState (Z i)}
    {hy : ∀ i, IsQuantumState (B i)} :
    StepRows u v hz hy R ↔ RowTests realFamily u v hz hy R := by
  constructor
  · intro z K _ _ _ a s h
    have : Nonempty (sample u hz a s).D := ‹Nonempty u.F›
    have : Nonempty (sample v hy a s).D := ‹Nonempty v.F›
    exact arc_extend (z K a s h)
  · intro z K _ _ _ a s h
    have y := z K a s h
    exact ⟨fun w i _ => y.1 w i,fun b t w i _ => y.2 b t w i⟩

theorem phase_rate_steps [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z B R) (hm : HasMeet B)
    (p : Nonempty u.F → StepRows u v hz hy R) (hr : 0 ≤ r) (lt : r < R) :
    EventuallyFloor (plainBlocks Z B) r := by
  rcases isEmpty_or_nonempty u.F with empty|ne
  · exact rate_empty hz hy hnz hny h₀ h₁ sq hm u hr lt
  have : Nonempty v.F := v.nonempty hm
  exact phase_rate hz hy hnz hny h₀ h₁ sq hm (steps_iff.mp (p ne)) hr lt

end CircleRead
#print axioms CircleRead.steps_iff
#print axioms CircleRead.phase_rate_steps
