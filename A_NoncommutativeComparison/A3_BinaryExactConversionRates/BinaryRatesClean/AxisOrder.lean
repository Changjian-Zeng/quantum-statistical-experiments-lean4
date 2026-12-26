import AxisData

noncomputable section
namespace CircleLimits
open Matrix Real QCert ExteriorPowers
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] {x : D → ℂ}

omit [DecidableEq D] in
theorem axis_action (x z : D → ℂ) : axis x *ᵥ z = (star x ⬝ᵥ z) • x := by
  rw [axis, vecMulVec_mulVec]
  funext i
  exact mul_comm (x i) (star x ⬝ᵥ z)

theorem axial_lower (u : star x ⬝ᵥ x = 1) {t : ℝ} (h : 0 ≤ t) :
    1 ≤ axial x t := by
  have a : axis x ≤ 1 := by
    have e : inverseForm (1 : Sq D) x = 1 := by
      rw [inverseForm, inv_one, one_mulVec, u, Complex.one_re]
    simpa only [axis, one_smul] using (inverse_order Matrix.PosDef.one x zero_le_one).mpr e.le
  calc
    (1 : Sq D) = axis x + (1 : ℝ) • (1 - axis x) := by rw [one_smul, add_sub_cancel]
    _ ≤ axial x t := add_le_add_right
      (smul_le_smul_of_nonneg_right (one_le_exp_iff.mpr h) (sub_nonneg.mpr a)) _

theorem axial_quad (u : star x ⬝ᵥ x = 1) (t : ℝ) : quad (axial x t) x = 1 := by
  rw [quad, axial, add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, axis_action, u,
    one_smul, sub_self, smul_zero, add_zero, u, Complex.one_re]

end CircleLimits

#print axioms CircleLimits.axis_action
#print axioms CircleLimits.axial_lower
#print axioms CircleLimits.axial_quad
