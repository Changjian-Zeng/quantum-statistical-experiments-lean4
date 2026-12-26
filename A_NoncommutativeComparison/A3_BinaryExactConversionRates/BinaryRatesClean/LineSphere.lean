import LineSurface
import LineScale
import LinePull
import MomentConclusion
import ExpandingRay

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

def LineChecks (p : J → L → ℝ) (N : J → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ W : Packet L, 2 ≤ Fintype.card W.D → ∀ y : L → ℝ, LineMean (envelope p N W y)

theorem surface_of_lines (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (a : LineChecks p N) : SurfaceChecks p N := by
  intro W dim y x u m _ t _
  have : Nonempty W.D := Fintype.card_pos_iff.mp (by omega)
  have b := envelope_continuous (d.data hd) W y
  have l := envelope_positive d.left (d.data hd).has.nonempty d.nn d.total d.upper W y
  have s := envelope_scale p N W y
  exact surface_of_line (pulled_cont b x t) (pulled_pos s l u t) (pull_scale s x t)
    (pull_phase (fun z _ hc => envelope_phase p N W y z hc) x t)
    (pull_line (line_scale b l s (a W dim y)) u t) x m

theorem sphere_of_lines (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (a : LineChecks p N) : SphereInput p N :=
  sphere_of_static hd d (static_of_checks hd d (surface_of_lines hd d a))

theorem finite_of_lines (r : Ordinary c g) (e : Expanding g) (d : CircleLaw c p N M)
    (a : LineChecks p N) :
    FiniteTest c g (fun i : {i // p i = degreePart c} => M i.val) :=
  finite_of_expanding r e d (sphere_of_lines r.degree d a)

end SphereCalculus
#print axioms SphereCalculus.LineChecks
#print axioms SphereCalculus.surface_of_lines
#print axioms SphereCalculus.sphere_of_lines
#print axioms SphereCalculus.finite_of_lines
