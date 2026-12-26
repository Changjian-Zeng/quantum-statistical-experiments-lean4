import StaticTransport
import FormMass
import StaticValue

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open RayForms
open scoped Matrix.Norms.L2Operator
variable [DecidableEq D]

variable {x : D → ℂ} {B : (D → ℂ) → ℝ} {m : ℕ}

variable [Nonempty D]

theorem zero_integral (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (m : ℕ) (v w : ↥(typeSet D m) → ℂ) :
    (∫ z, residual B x 0 m (symColumn D m *ᵥ v) (symColumn D m *ᵥ w) z ∂directions D) =
      quad (gramAt B x m 0) w - 2 * (star w ⬝ᵥ (gramOne B x m 0 *ᵥ v)).re +
        quad (gramTwo B x m 0) v := by
  have r := residual_integral b p u 0 m v w
  rw [mul_zero, Real.exp_zero, one_mul] at r
  refine Eq.trans (integral_congr_ae ((directions_unit D).mono (fun z q => ?_))) r
  simp [axis_density u q, tilt, height]

theorem static_minimum (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (u : star x ⬝ᵥ x = 1) (hm : 0 < m) {j} (hj : symmetricWord D m j) :
    ∃ k, symmetricWord D m k ∧ ∀ l, symmetricWord D m l →
      (∫ z, residual B x 0 m j k z ∂directions D) ≤
        ∫ z, residual B x 0 m j l z ∂directions D := by
  obtain ⟨v,rfl⟩ := hj
  let A := gramOne B x m 0
  let G := gramAt B x m 0
  have h := gram_positive b p u hm 0
  have a : (gramOne B x m 0).IsHermitian := gram_hermitian _ _
  refine ⟨_,⟨G⁻¹ *ᵥ (A *ᵥ v),rfl⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  rw [zero_integral b p u, zero_integral b p u, projection_square h a, projection_square h a]
  apply add_le_add_left
  dsimp only [G,A]
  rw [sub_self, quad, mulVec_zero, dotProduct_zero, Complex.zero_re]
  exact (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg _)).1

omit [DecidableEq D] in
theorem zero_distance (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (x : D → ℂ) (m : ℕ) (j k : (Fin m → D) → ℂ) :
    (∫ z, residual B x 0 m j (-k) z ∂directions D) =
      mass B m (driftEval x m j - wordEval m k) - ∫ z, bendValue B x m j z ∂directions D := by
  simp_rw [static_point]
  exact integral_sub (mass_int b p m _) (bend_int b p x m j)

end SphereMoments
#print axioms SphereMoments.zero_integral
#print axioms SphereMoments.static_minimum
#print axioms SphereMoments.zero_distance
