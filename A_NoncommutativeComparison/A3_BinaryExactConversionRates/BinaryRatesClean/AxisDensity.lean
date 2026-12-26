import TiltGram
import SymEvaluation

noncomputable section

namespace SphereMoments

open Matrix QCert CongruentForms CircleLimits RayForms

variable {D : Type} [Fintype D] [DecidableEq D] {x z : D → ℂ}

theorem axis_quad (x : D → ℂ) (v : star z ⬝ᵥ z = 1) (t : ℝ) :
    quad (axial x t) z = height (axisCoord x z) t := by
  have e : (star z ⬝ᵥ (axis x *ᵥ z)).re = axisCoord x z := by
    rw [axis, outer_form, star_dotProduct z x, norm_star, axisCoord]
  rw [quad, axial, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_sub, v, Complex.add_re, ← Complex.coe_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, e, height]

theorem axis_density (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1) (t : ℝ) :
    density (axial x t) z =
      Real.exp (((Fintype.card D : ℝ) - 1) * t) * tilt (Fintype.card D) (axisCoord x z) t := by
  rw [density, axis_quad x v, axial_det u, tilt, sub_mul, one_mul, Real.exp_sub,
    Real.exp_nat_mul, div_eq_mul_inv, div_eq_mul_inv]

theorem value_identity (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1)
    (B : (D → ℂ) → ℝ) (m : ℕ) (t : ℝ) (w : ↥(typeSet D m) → ℂ) :
    valueAt B m (symColumn D m *ᵥ w) (axial x t) z =
      Real.exp (((Fintype.card D : ℝ) - 1) * t) *
        (weightZero B x m t z * ‖star w ⬝ᵥ pureCoord m z‖ ^ 2) := by
  rw [valueAt, sym_amplitude, axis_density u v, weightZero]
  ring

end SphereMoments

#print axioms SphereMoments.axis_quad
#print axioms SphereMoments.axis_density
#print axioms SphereMoments.value_identity
