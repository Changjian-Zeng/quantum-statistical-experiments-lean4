import ShiftJacobian

noncomputable section

namespace SphereMoments

open Matrix QCert CircleLimits
open scoped ComplexOrder MatrixOrder

variable {D : Type} [Fintype D]

def rayUnit (z : Space D) : D → ℂ := ‖z‖⁻¹ • z.ofLp

theorem ray_unit_scale (z : Space D) {r : ℝ} (p : 0 < r) :
    rayUnit (r • z) = rayUnit z := by
  rw [rayUnit, norm_smul, Real.norm_eq_abs, abs_of_pos p, _root_.mul_inv_rev,
    WithLp.ofLp_smul, smul_smul, mul_assoc, inv_mul_cancel₀ p.ne', mul_one, rayUnit]

theorem ray_unit_shell (v : Shell D) {r : ℝ} (p : 0 < r) :
    rayUnit (r • v.val) = shellVec v := by
  rw [ray_unit_scale _ p, rayUnit, show ‖v.val‖ = 1 by simp, inv_one, one_smul, shellVec]

theorem ray_norm (z : Space D) :
    Real.sqrt (star z.ofLp ⬝ᵥ z.ofLp).re = ‖z‖ := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K]
  change Real.sqrt ((‖z‖ : ℂ) ^ 2).re = ‖z‖
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg z)]

variable [DecidableEq D] {A : Sq D}

theorem ray_unit_shift (_h : A.PosDef) (v : Shell D) {r : ℝ} (p : 0 < r) :
    rayUnit (realAction (CFC.sqrt (A⁻¹)) (r • v.val)) = direction A (shellVec v) := by
  have e : (realAction (CFC.sqrt (A⁻¹)) v.val).ofLp = shifted A (shellVec v) := rfl
  rw [map_smul, ray_unit_scale _ p, rayUnit, direction, normalFactor, ← e, ray_norm]

theorem quad_shift (h : A.PosDef) (v : Shell D) (r : ℝ) :
    quad A (realAction (CFC.sqrt (A⁻¹)) (r • v.val)).ofLp = r ^ 2 := by
  rw [map_smul, WithLp.ofLp_smul, quad_scale]
  exact (congrArg (r ^ 2 * ·) (shifted_quad h (shell_one v))).trans (mul_one _)

end SphereMoments

#print axioms SphereMoments.rayUnit
#print axioms SphereMoments.ray_unit_scale
#print axioms SphereMoments.ray_unit_shell
#print axioms SphereMoments.ray_norm
#print axioms SphereMoments.ray_unit_shift
#print axioms SphereMoments.quad_shift
