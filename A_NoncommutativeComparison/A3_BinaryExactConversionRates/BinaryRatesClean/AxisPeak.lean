import VariationPeak
import AxisPhase
import PhaseEnvelope
import SphereCompact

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

theorem axis_peak [IsProbabilityMeasure μ]
    (s : AngularLaw μ) (u : star x ⬝ᵥ x = 1)
    (ae : ∀ᵐ z ∂μ, star x ⬝ᵥ z ≠ 0) (c : Continuous B)
    (pos : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (phase : ∀ a : ℂ, ‖a‖ = 1 → B (a • x) = B x)
    (v : ∀ m, 0 < m → Variation μ B x m) :
    lengthPeak μ B x := by
  obtain ⟨K,q⟩ := unit_bound (F := B) (fun _ _ => c.continuousAt)
  have b (z) (e : star z ⬝ᵥ z = 1) : 0 < B z ∧ B z ≤ K :=
    ⟨pos z e,(le_abs_self _).trans (q z e)⟩
  apply variation_peak (sphere_of_angular s) u b v
  intro m _
  obtain ⟨R,r⟩ := unit_bound (F := axialTest x B m)
    (fun z e => axial_continuous c m (pos z e))
  apply angular_limit s (axial_pos u) (axial_measurable x c m) r
  filter_upwards [ae] with z hz
  obtain ⟨a,p,w,t⟩ := axis_phase u hz
  have l := (axial_continuous (x := x) c m (pos _ w)).tendsto.comp t
  rw [axial_value u m p (phase a p)] at l
  exact l

end CircleLimits
#print axioms CircleLimits.axis_peak
