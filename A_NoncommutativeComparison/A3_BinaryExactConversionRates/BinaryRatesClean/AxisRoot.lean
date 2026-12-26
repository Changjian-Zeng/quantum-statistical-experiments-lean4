import AxisData

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] {x : D → ℂ}

omit [DecidableEq D] in
theorem root_axis_idem (u : star x ⬝ᵥ x = 1) : axis x * axis x = axis x := by
  ext i j : 1
  have e := congrArg (fun z : ℂ => x i * z * star x j) u
  simpa only [axis, Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.mul_sum,
    Finset.sum_mul, mul_assoc, one_mul] using e

theorem root_axial_mul (u : star x ⬝ᵥ x = 1) (s t : ℝ) :
    axial x s * axial x t = axial x (s + t) := by
  have p := root_axis_idem u
  have a : axis x * (1 - axis x) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, p, sub_self]
  have b : (1 - axis x) * axis x = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, p, sub_self]
  have c : (1 - axis x) * (1 - axis x) = 1 - axis x := by
    rw [Matrix.sub_mul, Matrix.one_mul, a, sub_zero]
  simp only [axial, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    p, a, b, c, smul_zero, add_zero, zero_add, smul_smul, exp_add, mul_comm (exp t) (exp s)]

theorem root_axial_cancel (u : star x ⬝ᵥ x = 1) (t : ℝ) :
    axial x t * axial x (-t) = 1 := by
  rw [root_axial_mul u, add_neg_cancel, axial, exp_zero, one_smul, add_sub_cancel]

theorem axial_pos (u : star x ⬝ᵥ x = 1) (t : ℝ) : (axial x t).PosDef := by
  have h : (axis x).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  have q : (1 - axis x).PosSemidef := by
    apply atAngle_proj_pos (Matrix.isHermitian_one.sub h.1).eq
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      root_axis_idem u, sub_self, sub_zero]
  apply (h.add (q.smul (exp_pos t).le)).posDef_iff_isUnit.mpr
  apply isUnit_of_mul_isUnit_left (y := axial x (-t))
  change IsUnit (axial x t * axial x (-t))
  rw [root_axial_cancel u]
  exact isUnit_one

theorem axial_root (u : star x ⬝ᵥ x = 1) (t : ℝ) :
    CFC.sqrt ((axial x t)⁻¹) = axial x (-t / 2) := by
  have p : (axial x t)⁻¹ = axial x (-t / 2) ^ 2 := by
    rw [sq, root_axial_mul u, show -t / 2 + -t / 2 = -t by ring]
    exact Matrix.inv_eq_right_inv (root_axial_cancel u t)
  rw [p, CFC.sqrt_sq _ (axial_pos u _).posSemidef.nonneg]

end CircleLimits

#print axioms CircleLimits.root_axis_idem
#print axioms CircleLimits.root_axial_mul
#print axioms CircleLimits.root_axial_cancel
#print axioms CircleLimits.axial_pos
#print axioms CircleLimits.axial_root
