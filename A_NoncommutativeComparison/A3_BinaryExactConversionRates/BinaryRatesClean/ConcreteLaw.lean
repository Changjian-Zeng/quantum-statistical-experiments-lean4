import PhaseBlend

noncomputable section
namespace CircleRead
open Matrix MeasureTheory Filter Topology Set
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

open SphereCalculus SphereMoments CircleLimits JointGrid CongruentForms ExteriorPowers QCert
variable {L : Type} [Fintype L] 

open Real SingleSign
def partner (i : PhaseLabel L) := readOp (reflect i)

theorem circle_law {c : L → ℝ} (n : ∀ i, 0 ≤ c i) (d : 0 < ∑ i, c i) :
    CircleLaw c freq readOp partner where
  left := compatible_read
  right i := compatible_read (reflect i)
  cj := read_reflect
  iv := read_inverse
  nn := freq_nn
  total := freq_total
  atom := read_atom
  upper := read_upper
  scalar i e y := by rw [phase_scalar,e]
  blend := read_blend
  adjust W := by
    have b (i : L) : 0 ≤ degreePart c i := div_nonneg (n i) d.le
    have t : ∑ i, degreePart c i = 1 := by
      unfold degreePart
      rw [← Finset.sum_div,div_self d.ne']
    obtain ⟨C,_,u⟩ := read_adjust W _ b t
    exact ⟨C,u⟩

theorem label_read : LabelRead (freq (L := L)) readOp PhaseLabel.pick :=
  read_of_scale base_read phase_tilt

theorem disk_checks : DiskChecks (freq (L := L)) readOp := by
  intro inst W dim y
  let c := fun _ : L => (1 : ℝ)
  have n (i) : 0 ≤ c i := one_pos.le
  have d : 0 < ∑ i, c i := Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty
  exact disk_checks_of_read d (circle_law n d) PhaseLabel.pick PhaseLabel.meas label_cover label_read W dim y

theorem concrete_sphere {c : L → ℝ} (n : ∀ i, 0 ≤ c i) (d : 0 < ∑ i, c i) :
    SphereInput (freq (L := L)) readOp :=
  sphere_of_disks d (circle_law n d) disk_checks

end CircleRead
#print axioms CircleRead.partner
#print axioms CircleRead.circle_law
#print axioms CircleRead.label_read
#print axioms CircleRead.disk_checks
#print axioms CircleRead.concrete_sphere
