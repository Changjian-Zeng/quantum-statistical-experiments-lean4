import AxisData

noncomputable section
namespace CircleLimits
open Matrix QCert Real

variable {D : Type} [Fintype D] [DecidableEq D] {x : D → ℂ}

theorem axis_update (u : star x ⬝ᵥ x = 1) (c : ℂ) :
    ((1 : Sq D) + c • axis x).det = 1 + c := by
  let V : Matrix D Unit ℂ := Matrix.of (fun i _ => c * x i)
  let W : Matrix Unit D ℂ := Matrix.of (fun _ j => star x j)
  have a : V * W = c • axis x := by
    ext i j : 1
    simp [Matrix.mul_apply, V, W, axis, vecMulVec_apply, mul_assoc]
  have b : (W * V) default default = c := by
    change (star x ⬝ᵥ c • x) = c
    rw [dotProduct_smul, u, smul_eq_mul, mul_one]
  rw [← a, det_one_add_mul_comm, det_unique, Matrix.add_apply, Matrix.one_apply_eq, b]

theorem axial_det (u : star x ⬝ᵥ x = 1) (t : ℝ) :
    (axial x t).det.re = (exp t)^Fintype.card D * (exp t)⁻¹ := by
  let c := (exp t)⁻¹ - 1
  have a : exp t * c = 1 - exp t := by
    rw [show c = (exp t)⁻¹ - 1 from rfl, mul_sub, mul_inv_cancel₀ (exp_pos t).ne', mul_one]
  have e : axial x t = (exp t : ℂ) • ((1 : Sq D) + (c : ℂ) • axis x) := by
    rw [Complex.coe_smul, Complex.coe_smul, smul_add, smul_smul, a,
      sub_smul, one_smul, axial, smul_sub]
    abel
  rw [e, det_smul, axis_update u, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp [c]

end CircleLimits

#print axioms CircleLimits.axis_update
#print axioms CircleLimits.axial_det
