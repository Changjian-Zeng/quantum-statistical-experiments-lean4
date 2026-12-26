import AxisRoot
import AxisOrder

noncomputable section
namespace CircleLimits
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {x z : D → ℂ}

theorem orthogonal_direction (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1) (t : ℝ) :
    star x ⬝ᵥ direction (axial x t) z = 0 ↔ star x ⬝ᵥ z = 0 := by
  have ne := Complex.ofReal_ne_zero.mpr (normal_pos (axial_pos u t) v).ne'
  have axisValue : star x ⬝ᵥ shifted (axial x t) z = star x ⬝ᵥ z := by
    rw [shifted, axial_root u, axial, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec,
      axis_action, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, u, smul_eq_mul, mul_one, sub_self, smul_zero, add_zero]
  rw [direction, dotProduct_smul, axisValue, ← Complex.coe_smul, smul_eq_mul,
    mul_eq_zero, or_iff_right ne]

theorem orthogonal_quad (v : star z ⬝ᵥ z = 1) (t : ℝ) (h : star x ⬝ᵥ z = 0) :
    quad (axial x t) z = Real.exp t := by
  rw [quad, axial, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, axis_action, h,
    zero_smul, sub_zero, zero_add, dotProduct_smul, v, ← Complex.coe_smul, smul_eq_mul,
    mul_one, Complex.ofReal_re]

end CircleLimits
#print axioms CircleLimits.orthogonal_direction
#print axioms CircleLimits.orthogonal_quad
