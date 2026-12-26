import ShearData
import PowerOrthogonal

noncomputable section
namespace SphereCalculus
open Matrix SphereMoments MeasureTheory

theorem phase_norm_sq {w : Unit → ℂ} (u : star w ⬝ᵥ w = 1) : ‖w ()‖ ^ 2 = 1 := by
  have h : star (w ()) * w () = 1 := by simpa [dotProduct] using u
  rw [Complex.star_def, Complex.conj_mul'] at h
  exact_mod_cast h

variable {D : Type} [Fintype D]

theorem angle_point (x y z : D → ℂ) {w : Unit → ℂ} (u : star w ⬝ᵥ w = 1) :
    coeffR x y z (Complex.I • w) ^ 2 + coeffR x y z w ^ 2 =
      4 * axisCoord x z * axisCoord y z := by
  have d : ‖w () * angle x y z‖^2 = axisCoord x z * axisCoord y z := by
    rw [norm_mul, mul_pow, phase_norm_sq u, one_mul, angle, norm_mul, norm_star,
      mul_pow, axisCoord, axisCoord]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at d
  rw [coeffR, Pi.smul_apply, smul_eq_mul, mul_assoc Complex.I, Complex.I_mul_re, coeffR]
  linear_combination 4 * d

theorem angle_mean (x y z : D → ℂ) :
    (∫ w, coeffR x y z w ^ 2 ∂directions Unit) = 2 * axisCoord x z * axisCoord y z := by
  let _ := directions_prob Unit
  let f := fun w => coeffR x y z w ^ 2
  have c : Continuous f :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_apply ()).mul continuous_const))).pow 2
  have d : Continuous (fun w => f (Complex.I • w)) :=
    c.comp ((continuous_const (y := Complex.I)).smul
      (continuous_id (X := Unit → ℂ)))
  have i : Integrable f (directions Unit) := shell_int fun _ _ => c.continuousAt
  have j : Integrable (fun w => f (Complex.I • w)) (directions Unit) :=
    shell_int fun _ _ => d.continuousAt
  have e : (∫ w, f (Complex.I • w) + f w ∂directions Unit) =
      ∫ _w, 4 * axisCoord x z * axisCoord y z ∂directions Unit :=
    integral_congr_ae ((directions_unit Unit).mono fun _ u => angle_point x y z u)
  rw [integral_add j i, phase_real Complex.norm_I c, integral_const, probReal_univ,
    one_smul] at e
  change (∫ w, f w ∂directions Unit) = _
  linarith only [e]

end SphereCalculus

#print axioms SphereCalculus.phase_norm_sq
#print axioms SphereCalculus.angle_point
#print axioms SphereCalculus.angle_mean
