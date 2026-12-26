import RowTransfer
import RationalSample
import ReadingConclusion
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

def RowTests (T : System) (u : Charts Z) (v : Charts B)
    (hz : ∀ i, IsQuantumState (Z i)) (hy : ∀ i, IsQuantumState (B i)) (R : ℝ) : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (a : K → Fin 2) (s : K → ℝ),
    RationalRows a s →
    SignedRows T s R (sample u hz a s) (sample v hy a s)

theorem row_grid [Nonempty u.F] [Nonempty v.F] (valid : Certified T)
    (p : RowTests T u v hz hy R) : LogReadings u v hz hy R 2 := by
  classical
  intro k _ hk f rd
  let _ := slots_finite hk
  let _ := Fintype.ofFinite (Slots k)
  obtain ⟨P,dp,hP,c,g,F,h,e⟩ := represent_reading (slots_open hk) rd
  obtain ⟨l,hl⟩ := hP
  have : Nonempty {i // P i} := ⟨⟨l,hl⟩⟩
  have z := p _ _ _ (rational_trim hk P)
  rw [sample_trim u hz hk P,sample_trim v hy hk P] at z
  have : Nonempty (trim P (chartPacket u hz hk)).D := ‹Nonempty u.F›
  have : Nonempty (trim P (chartPacket v hy hk)).D := ‹Nonempty v.F›
  rw [e,e]
  exact signed_transfer valid z h

theorem row_grid_any [Nonempty u.F] [Nonempty v.F] (valid : Certified T)
    (p : RowTests T u v hz hy R) (u' : Charts Z) (v' : Charts B) :
    LogReadings u' v' hz hy R 2 := log_choice (row_grid valid p)

end SlopeForms
#print axioms SlopeForms.RowTests
#print axioms SlopeForms.row_grid
#print axioms SlopeForms.row_grid_any
