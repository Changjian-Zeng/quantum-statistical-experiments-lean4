import ShearVolume

noncomputable section

namespace SphereCalculus

open Matrix SphereMoments
open scoped ComplexOrder

variable {D : Type} [Fintype D] {x y z : D → ℂ} {w : Unit → ℂ}

theorem shear_den (h : FramePair x y) (hw : star w ⬝ᵥ w = 1)
    (hz : star z ⬝ᵥ z = 1) (r : ℝ) :
    massSq (shear x y (-((r : ℂ) * w ())) z) =
      den (axisCoord x z) (coeffR x y z w) r := by
  let a := -((r : ℂ) * w ()) * (star x ⬝ᵥ z)
  have unit : ‖w ()‖ ^ 2 = 1 := by
    simpa only [dotProduct, Fintype.sum_unique, Pi.star_apply, norm_mul, norm_star,
      norm_one, sq] using congrArg norm hw
  have sqr : (star a * a).re = r ^ 2 * axisCoord x z := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, axisCoord]
    unfold a
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      mul_pow, unit, sq_abs, mul_one]
  have cross : (a * (star z ⬝ᵥ y)).re = -(r * (w () * angle x y z).re) := by
    have e : a * (star z ⬝ᵥ y) = -((r : ℂ) * (w () * angle x y z)) := by
      rw [star_dotProduct z y, angle]
      unfold a
      ring
    rw [e, Complex.neg_re, Complex.re_ofReal_mul]
  have other : (star a * (star y ⬝ᵥ z)).re = (a * (star z ⬝ᵥ y)).re := by
    rw [star_dotProduct y z, ← star_mul', Complex.star_def, Complex.conj_re]
  change (star (z + a • y) ⬝ᵥ (z + a • y)).re = _
  rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hz, h.2.2,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, Complex.add_re,
    Complex.add_re, Complex.add_re, Complex.one_re, other, cross, sqr, den, coeffR]
  ring

theorem den_pos (h : FramePair x y) (hw : star w ⬝ᵥ w = 1)
    (hz : star z ⬝ᵥ z = 1) (r : ℝ) :
    0 < den (axisCoord x z) (coeffR x y z w) r := by
  have ne : z ≠ 0 := fun e => by simp [e] at hz
  rw [← shear_den h hw hz r]
  exact (Complex.pos_iff.mp
    (Matrix.dotProduct_star_self_pos_iff.mpr (shear_ne h _ ne))).1

end SphereCalculus

#print axioms SphereCalculus.shear_den
#print axioms SphereCalculus.den_pos
