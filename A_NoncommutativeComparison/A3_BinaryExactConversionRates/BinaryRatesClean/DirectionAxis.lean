import AxisDensity
import TiltSmooth

noncomputable section
namespace SphereMoments
open Matrix QCert CircleLimits
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] {x z : D → ℂ}

theorem direction_unit {A : Sq D} (h : A.PosDef) {z : D → ℂ} (v : star z ⬝ᵥ z = 1) :
    star (direction A z) ⬝ᵥ direction A z = 1 :=
  normal_unit h v

theorem direction_coord (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1) (t : ℝ) :
    axisCoord x (direction (axial x t) z) =
      height (axisCoord x (direction (axial x t) z)) t * axisCoord x z := by
  have h := axial_pos u t
  have dot : star x ⬝ᵥ shifted (axial x t) z = star x ⬝ᵥ z := by
    rw [shifted, axial_root u, axial, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec,
      axis_action, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, u, smul_eq_mul, mul_one, sub_self, smul_zero, add_zero]
  rw [← axis_quad x (direction_unit h v), direction, quad_scale, shifted_quad h v, mul_one,
    axisCoord, axisCoord, dotProduct_smul, dot, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem direction_coeff (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1) (t : ℝ) :
    drift (Fintype.card D) (axisCoord x (direction (axial x t) z)) t =
      drift (Fintype.card D) (axisCoord x z) 0 ∧
    bend (Fintype.card D) (axisCoord x (direction (axial x t) z)) t =
      bend (Fintype.card D) (axisCoord x z) 0 := by
  let p := axisCoord x z
  let q := axisCoord x (direction (axial x t) z)
  let d := Fintype.card D
  have e : q = height q t * p := direction_coord u v t
  have hp : 0 < height q t := height_pos (axis_mem u (direction_unit (axial_pos u t) v)) t
  have s : Real.exp t * (1 - q) = height q t * (1 - p) := by
    rw [mul_sub (height q t), mul_one, ← e, height]
    ring
  have h0 : height p 0 = 1 := by simp [height]
  change drift d q t = drift d p 0 ∧ bend d q t = bend d p 0
  simp only [drift, bend, Real.exp_zero, h0, mul_one, one_pow, div_one]
  constructor
  · rw [div_eq_iff hp.ne', mul_assoc, s]
    ring
  · rw [div_eq_iff (pow_ne_zero 2 hp.ne'), mul_assoc (d : ℝ) (Real.exp t), s]
    calc
      _ = (d : ℝ) * (height q t * (1 - p)) * (height q t * p) :=
        congrArg ((d : ℝ) * (height q t * (1 - p)) * ·) e
      _ = _ := by ring

end SphereMoments

#print axioms SphereMoments.direction_unit
#print axioms SphereMoments.direction_coord
#print axioms SphereMoments.direction_coeff
