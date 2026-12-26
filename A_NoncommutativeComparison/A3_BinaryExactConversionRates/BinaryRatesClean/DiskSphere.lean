import DiskMean
import LabelRead
import LineConclusion

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open Real QuantumCommon BlockDiagMemory SingleSign TraceStates PeakForms
open WordFixed RegularBridge WindowBridge ConsumerShift ConsumerResolvent ConsumerColumn
variable {L : Type} [Fintype L] {J : Type*} {p : J → L → ℝ}
variable {c : L → ℝ} {g : Packet L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}

def DiskChecks (p : J → L → ℝ) (N : J → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ [_n : Nonempty L], ∀ W : Packet L, 2 ≤ Fintype.card W.D → ∀ y : L → ℝ,
    DiskLaw (envelope p N W y) (labelMin W y)

theorem disk_checks_of_read (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (k : J → (Unit → ℂ) → L) (m : ∀ i l, MeasurableSet {w | k i w = l})
    (u : ∀ f : (Unit → ℂ) → L, (∀ l, MeasurableSet {w | f w = l}) → ∃ i, k i = f)
    (r : LabelRead p N k) : DiskChecks p N :=
  by
    intro _ W _ y
    exact disk_of_read hd d k m u r W y

theorem line_of_disks (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (a : DiskChecks p N) : LineChecks p N := by
  intro W dim y
  have : Nonempty W.D := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty L := by
    by_contra! l
    simp at hd
  have b := envelope_continuous (d.data hd) W y
  exact line_of_disk b (fun _ hz => envelope_pos_at hd d W y hz) (envelope_norm p N W y)
    (disk_mean b (label_cont W y) (a W dim y))

theorem sphere_of_disks (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (a : DiskChecks p N) : SphereInput p N :=
  sphere_of_lines hd d (line_of_disks hd d a)

theorem finite_of_disks (r : Ordinary c g) (e : Expanding g) (d : CircleLaw c p N M)
    (a : DiskChecks p N) :
    FiniteTest c g (fun i : {i // p i = degreePart c} => M i.val) :=
  finite_of_lines r e d (line_of_disks r.degree d a)

end SphereCalculus
#print axioms SphereCalculus.DiskChecks
#print axioms SphereCalculus.disk_checks_of_read
#print axioms SphereCalculus.line_of_disks
#print axioms SphereCalculus.sphere_of_disks
#print axioms SphereCalculus.finite_of_disks
