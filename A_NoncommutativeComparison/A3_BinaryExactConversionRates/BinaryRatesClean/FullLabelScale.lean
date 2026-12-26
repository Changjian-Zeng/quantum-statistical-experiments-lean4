import LabelSlope
import LabelOrder
import ReadCriterion
noncomputable section
namespace DiskForms
open TargetForms SphereCalculus SphereMoments CircleLimits
open NearForms CommonForms
open ExteriorPowers RayForms
open JointGrid SingleSign CongruentForms TraceStates PeakForms Real Matrix QCert QuantumCommon BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000
variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype L] {c : L → ℝ} {g : Packet L → ℝ} {X Y Z : Packet L}
open Filter Topology

variable {J : Type*} {p : J → L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}

theorem scalar_complete {F : ∀ W : Packet L, Sq W.D} {w : L → ℝ}
    (n : Compatible F) (hs : ∑ i, w i = 1) (a : ∀ W, F W ≤ ∑ i, w i • W.val i)
    (y : L → ℝ) : F (scalarInput y) = exp (CircleLimits.slope w y) • (1 : Sq Unit) := by
  have b := label_slope w y hs (fun t => labelValue F (fun i => t * y i))
    (fun t => label_pos n _) (fun r s => by
      simp only [add_mul]
      exact label_mul n _ _) (fun t => label_le a _)
  simp only [one_mul] at b
  rw [label_eq n y,b]

theorem label_scale (d : CircleLaw c p N M) : LabelScale p N :=
  fun i => label_tilt (d.total i) (d.left i)
    (scalar_complete (d.left i) (d.total i) (d.upper i))

def Readings (N : J → ∀ W : Packet L, Sq W.D) : Prop :=
  ∃ k : J → (Unit → ℂ) → L,
    (∀ i l, MeasurableSet {w | k i w = l}) ∧
    (∀ f : (Unit → ℂ) → L, (∀ l, MeasurableSet {w | f w = l}) → ∃ i, k i = f) ∧
    BaseRead N k

theorem disks_of_readings (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (r : Readings N) : DiskChecks p N := by
  obtain ⟨k,m,u,b⟩ := r
  exact disk_checks_of_read hd d k m u (read_of_scale b (label_scale d))

theorem static_of_disks (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (a : DiskChecks p N) : StaticChecks p N :=
  static_of_checks hd d (surface_of_lines hd d (line_of_disks hd d a))
end DiskForms
#print axioms DiskForms.scalar_complete
#print axioms DiskForms.label_scale
#print axioms DiskForms.Readings
#print axioms DiskForms.disks_of_readings
#print axioms DiskForms.static_of_disks
