import ConcreteLaw
import PhysicalRows

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open SlopeForms DiskForms
open WordFixed QuantumCommon BlockDiagMemory RegularBridge WindowBridge
open ConsumerShift ConsumerResolvent ConsumerColumn

def realFamily : SlopeForms.System :=
  fun _ => ⟨PhaseLabel _,freq,readOp,partner⟩

theorem readings : Readings (readOp (L := L)) :=
  ⟨PhaseLabel.pick,PhaseLabel.meas,label_cover,base_read⟩

theorem phase_certified : Certified realFamily := by
  apply certify
  · intro K f _ w n t
    exact circle_law n (by rw [t]; exact one_pos)
  · intro K f _
    exact readings

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r R : ℝ} {u : Charts Z} {v : Charts B}

theorem phase_rate [Nonempty G]
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i))
    (hnz : Z 0 * Z 1 ≠ 0) (hny : B 0 * B 1 ≠ 0)
    (h₀ : ¬ LinearMap.range (Z 0).mulVecLin ≤ LinearMap.range (Z 1).mulVecLin)
    (h₁ : ¬ LinearMap.range (Z 1).mulVecLin ≤ LinearMap.range (Z 0).mulVecLin)
    (sq : SquareRate Z B R) (hm : HasMeet B)
    (p : RowTests realFamily u v hz hy R) (hr : 0 ≤ r) (lt : r < R) :
    EventuallyFloor (plainBlocks Z B) r := by
  rcases isEmpty_or_nonempty u.F with empty|ne
  · exact rate_empty hz hy hnz hny h₀ h₁ sq hm u hr lt
  have : Nonempty v.F := v.nonempty hm
  exact rate_from_log hz hy hnz hny h₀ h₁ sq hm (row_grid phase_certified p) hr lt

end CircleRead
#print axioms CircleRead.realFamily
#print axioms CircleRead.readings
#print axioms CircleRead.phase_certified
#print axioms CircleRead.phase_rate
