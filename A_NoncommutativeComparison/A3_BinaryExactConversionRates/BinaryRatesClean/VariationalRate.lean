import VariationalPair
import ArcConclusion

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open SlopeForms DiskForms TargetForms SingleSign
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

theorem direct_signed_iff [DecidableEq L] {w : L → ℝ} {R : ℝ} {X Y : Packet L} :
    DirectSigned w R X Y ↔ ArcSigned w R X Y := by
  have same (i : PhaseLabel L) : directRead i = partner i := funext (direct_eq i)
  unfold DirectSigned ArcSigned
  simp only [same]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro z hw i hi h
    exact (direct_slope i w R _ _).mp (z hw _ _ (left_steps hi) (right_steps hi)
      (fun l => by rw [marginal,← marginal_sum]; exact h l))
  · intro z hw a b ha hb h
    exact (direct_slope (joinLabel a b) w R _ _).mpr
      (z hw _ (join_steps ha hb) (fun l => by rw [marginal_sum]; exact h l))

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r R : ℝ} {u : Charts Z} {v : Charts B}

def DirectRows (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (R : ℝ) : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (a : K → Fin 2) (s : K → ℝ),
    RationalRows a s → DirectSigned s R (sample u hz a s) (sample v hy a s)

theorem direct_rows_iff {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)} :
    DirectRows u v hz hy R ↔ StepRows u v hz hy R := by
  simp only [DirectRows, StepRows, direct_signed_iff]

theorem variational_rate [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z B R) (hm : HasMeet B)
    (p : Nonempty u.F → DirectRows u v hz hy R) (hr : 0 ≤ r) (lt : r < R) :
    EventuallyFloor (plainBlocks Z B) r :=
  phase_rate_steps hz hy hnz hny h₀ h₁ sq hm
    (fun ne => direct_rows_iff.mp (p ne)) hr lt

end CircleRead
#print axioms CircleRead.direct_signed_iff
#print axioms CircleRead.DirectRows
#print axioms CircleRead.direct_rows_iff
#print axioms CircleRead.variational_rate
