import CircleData
import AxisOrthogonal
import AxisDeterminant
import InvariantNull

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open MeasureTheory Filter Topology
variable [Fintype D] [DecidableEq D] {μ : Measure (D → ℂ)} {x : D → ℂ}
variable {B : (D → ℂ) → ℝ} {m : ℕ}

theorem axis_ae [IsProbabilityMeasure μ] (s : AngularLaw μ)
    (u : star x ⬝ᵥ x = 1) : ∀ᵐ z ∂μ, star x ⬝ᵥ z ≠ 0 := by
  let S := {z : D → ℂ | star x ⬝ᵥ z = 0}
  have ms : MeasurableSet S :=
    (isClosed_eq (continuous_const.dotProduct continuous_id) continuous_const).measurableSet
  have g : (exp 1)⁻¹ ≠ 1 := by simp
  have e := invariant_null s (axial_pos u 1) ms g (fun z v => orthogonal_direction u v 1)
    (fun z v h => by
      rw [density,axial_det u,orthogonal_quad v 1 h,mul_comm,
        mul_div_cancel_right₀ _ (pow_ne_zero _ (exp_pos _).ne')])
  rw [ae_iff]
  simpa only [not_not] using e

variable [Fintype L] {c : L → ℝ} {N M : I → ∀ W : Packet L, Sq W.D}

theorem section_of_sphere (d : CircleData c p N M) (s : SphereInput p N) :
    SectionLaw c p N where
  valid := d.left
  has := d.has
  mix W x u := matrix_mix d.left W x u (d.blend W)
  adjust W x u := by
    obtain ⟨C,q⟩ := d.adjust W
    exact adjust_forward d.left W x u q
  peak W x u := by
    have : Nonempty W.D := unit_space u
    obtain ⟨ν,pr,h,v⟩ := s W this
    apply sphere_section d.left d.has.nonempty d.nn d.total d.upper d.atom W x u
      (sphere_of_angular h)
    intro y
    exact axis_peak h u (axis_ae h u) (envelope_continuous d W y)
      (envelope_positive d.left d.has.nonempty d.nn d.total d.upper W y)
      (fun _ e => envelope_phase p N W y x e) (v y x u)

end CircleLimits
#print axioms CircleLimits.axis_ae
#print axioms CircleLimits.section_of_sphere
