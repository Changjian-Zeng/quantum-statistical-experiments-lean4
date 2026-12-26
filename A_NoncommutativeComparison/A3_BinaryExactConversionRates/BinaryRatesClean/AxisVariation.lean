import AxisData
import CurveBound
import VariationSign
import SphereFloor
import AngularLimit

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

def valueAt (B : (D → ℂ) → ℝ) (m : ℕ) (j : (Fin m → D) → ℂ) (A : Sq D) (z : D → ℂ) : ℝ :=
  amplitude z m j / B z ^ m * density A z

def Variation (μ : Measure (D → ℂ)) (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) : Prop :=
  ∃ (β : ℝ) (C C₁ C₂ : ℝ → ℝ),
    (∀ t ∈ Set.Ici (0:ℝ), 0 < C t) ∧
    (∀ t ∈ Set.Ici (0:ℝ), HasDerivAt C (C₁ t) t) ∧
    (∀ t ∈ Set.Ioi (0:ℝ), HasDerivAt C₁ (C₂ t) t) ∧
    (∀ t ∈ Set.Ioi (0:ℝ), ∃ V R U : ℝ, 0 ≤ V ∧
       C₂ t = C₁ t ^ 2 / C t + V + R - U - 2 * V ∧ R ≤ U) ∧
    (∀ t : ℝ, 0 ≤ t → ∃ j, symmetricWord D m j ∧ amplitude x m j = 1 ∧
      Integrable (valueAt B m j (axial x t)) μ ∧
      (∫ z, valueAt B m j (axial x t) z ∂μ) = exp (β*t) * C t) ∧
    (∀ t : ℝ, 0 ≤ t → exp (β*t) * C t ≤
        ∫ z, axialTest x B m z * density (axial x t) z ∂μ)

theorem origin_density (x : D → ℂ) {z : D → ℂ} (u : star z ⬝ᵥ z = 1) :
    density (axial x 0) z = 1 := by
  have e : axial x 0 = 1 := by simp [axial]
  simp [e, density, quad, u]

theorem cost_floor [Nonempty D] (s : SphereLaw μ) {A : Sq D} (h : A.PosDef)
    (lo : 1 ≤ A) (c : quad A x = 1) (p : 0 < m)
    {M : ℝ} (b : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z ∧ B z ≤ M)
    {j : (Fin m → D) → ℂ} (v : symmetricWord D m j) (e : amplitude x m j = 1)
    (fi : Integrable (valueAt B m j A) μ) :
    1 ≤ sizeAt D m * (M^m * ∫ z, valueAt B m j A z ∂μ) := by
  refine (sphere_floor s h lo c p v e).trans (mul_le_mul_of_nonneg_left ?_
    (show 0 ≤ sizeAt D m from Nat.cast_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_ae (sphere_density_integrable s h lo p v) (fi.const_mul _)
  filter_upwards [s.unit] with z uz
  have bp := (b z uz).1
  have den : 0 ≤ density A z :=
    div_nonneg (Complex.nonneg_iff.mp h.det_pos.le).1
      (pow_nonneg ((show (0:ℝ) ≤ 1 from zero_le_one).trans
        (direction_lower (by rw [one_smul]; exact lo) uz)) _)
  have a : 0 ≤ amplitude z m j := sq_nonneg _
  unfold valueAt
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ den
  calc
    _ = B z ^ m * (amplitude z m j / B z ^ m) := (mul_div_cancel₀ _ (pow_pos bp m).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp.le (b z uz).2 _)
      (div_nonneg a (pow_nonneg bp.le _))

end CircleLimits
#print axioms CircleLimits.valueAt
#print axioms CircleLimits.Variation
#print axioms CircleLimits.origin_density
#print axioms CircleLimits.cost_floor
