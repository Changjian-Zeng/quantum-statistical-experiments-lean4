import RangeWhole
import GradeRange
import MassLimit

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable {B : (D → ℂ) → ℝ} {m : ℕ}

abbrev FieldSpace (D : Type) := C(D → ℂ, ℂ)

structure FilteredRange (B : (D → ℂ) → ℝ) (m : ℕ)
    (F T : E →ₗ[ℝ] FieldSpace D) (V : ℕ → Submodule ℝ (FieldSpace D)) : Prop where
  base : V 0 ≤ F.range
  lower : ∀ n, ∀ y ∈ V (n+1), ∃ (a : ℝ) (z : E), 0 < a ∧ a • y - F z ∈ V n
  perturb : ∀ z, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ v ∈ V n, mass B m (T z - v) < ε

variable {F T : E →ₗ[ℝ] FieldSpace D} {V : ℕ → Submodule ℝ (FieldSpace D)}

theorem polynomial_range [Nonempty D] (b : Continuous B)
    (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (f : FilteredRange B m F T V)
    {C : ℝ} (c : 0 ≤ C)
    (est : ∀ t : ℝ, t ∈ Set.Icc 0 1 → ∀ z, mass B m (T z) ≤ C * mass B m ((F + t • T) z))
    {y : FieldSpace D} {n : ℕ} (h : y ∈ V n) (ε : ℝ) (e : 0 < ε) :
    ∃ z, mass B m (y - (F + T) z) < ε := by
  have a := grade_approx V f.base f.lower f.perturb
  have r := range_whole (mass_nn p m) (mass_sub b p m) (mass_smul B m)
    (inc_all le_sup_left le_sup_right) c est a
  obtain ⟨_,⟨z,rfl⟩,i⟩ := r y ((show F.range ≤ F.range ⊔ T.range from le_sup_left) (grade_range V f.base f.lower n h)) ε e
  exact ⟨z,i⟩

end SphereMoments
#print axioms SphereMoments.FieldSpace
#print axioms SphereMoments.FilteredRange
#print axioms SphereMoments.polynomial_range
