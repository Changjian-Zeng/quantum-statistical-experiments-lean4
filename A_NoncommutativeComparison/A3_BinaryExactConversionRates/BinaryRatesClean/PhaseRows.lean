import PhysicalRows
import ConcreteLaw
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
    {Z : Fin 2 → Sq I} {B : Fin 2 → Sq G} {r R : ℝ} {T : System}
    {u : Charts Z} {v : Charts B}
    {hz : ∀ i, IsQuantumState (Z i)} {hy : ∀ i, IsQuantumState (B i)}
open CircleRead

def phase : System := fun K => ⟨PhaseLabel K,freq,readOp,partner⟩

theorem phase_valid : Certified phase := by
  intro K f k w n t
  have d : 0 < ∑ i, w i := by rw [t]; exact one_pos
  have h := CircleRead.circle_law n d
  exact ⟨h,static_of_disks d h CircleRead.disk_checks⟩

def PhaseTests (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (R : ℝ) :=
  RowTests phase u v hz hy R

theorem log_of_phase [Nonempty u.F] [Nonempty v.F] (p : PhaseTests u v hz hy R) :
    LogReadings u v hz hy R 2 := row_grid phase_valid p

end SlopeForms
#print axioms SlopeForms.phase
#print axioms SlopeForms.phase_valid
#print axioms SlopeForms.PhaseTests
#print axioms SlopeForms.log_of_phase
