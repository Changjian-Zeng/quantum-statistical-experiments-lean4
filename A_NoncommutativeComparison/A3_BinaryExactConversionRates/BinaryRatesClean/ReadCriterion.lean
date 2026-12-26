import DiskConclusion
import LabelTilt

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

def BaseRead (N : J → ∀ W : Packet L, Sq W.D) (k : J → (Unit → ℂ) → L) : Prop :=
  ∀ (i : J) (W : Packet L) (x : W.D → ℂ),
    IsGLB {a | ∃ P, vecAt P 0 = x ∧ labelEnergy W 0 (k i) P = a}
      (inverseForm (N i W) x)

def LabelScale (p : J → L → ℝ) (N : J → ∀ W : Packet L, Sq W.D) : Prop :=
  ∀ (i : J) (W : Packet L) (y : L → ℝ),
    N i (tiltPacket W y) = exp (-CircleLimits.slope (p i) y) • N i W

theorem read_of_scale {k : J → (Unit → ℂ) → L} (b : BaseRead N k) (s : LabelScale p N) :
    LabelRead p N k := by
  intro i W y x
  have h := b i (tiltPacket W y) x
  rw [tilt_inverse (p i) (N i) W y x (s i W y)] at h
  convert h using 1
  ext a
  exact exists_congr fun P => and_congr_right fun _ => (congrArg (fun z => z = a)
    (tilt_energy W y (k i) P).symm).to_iff

theorem direction_of_read {J : Type} {p : J → L → ℝ} {N M : J → ∀ W : Packet L, Sq W.D}
    {X Y : Packet L} {a b : ℕ} (hd : 0 < ∑ i, c i) (d : CircleLaw c p N M)
    (k : J → (Unit → ℂ) → L) (m : ∀ i l, MeasurableSet {w | k i w = l})
    (u : ∀ f : (Unit → ℂ) → L, (∀ l, MeasurableSet {w | f w = l}) → ∃ i, k i = f)
    (t : BaseRead N k) (s : LabelScale p N)
    (v : ∀ i, p i = degreePart c →
      traceValue (M i) (∑ j, c j) X ^ a ≤ traceValue (M i) (∑ j, c j) Y ^ b) :
    DiskDirection c X Y a b :=
  ⟨J,p,N,M,d,disk_checks_of_read hd d k m u (read_of_scale t s),v⟩

end SphereCalculus
#print axioms SphereCalculus.BaseRead
#print axioms SphereCalculus.LabelScale
#print axioms SphereCalculus.read_of_scale
#print axioms SphereCalculus.direction_of_read
