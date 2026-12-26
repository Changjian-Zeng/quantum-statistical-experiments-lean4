import KernelTests

noncomputable section

namespace SphereCalculus

open Matrix MvPolynomial CircleLimits
open scoped ComplexOrder

variable {D : Type} [Fintype D]

theorem levi_scale (P : Poly D) (r : ℝ) (x y : D → ℂ) :
    quad (levi (C (r : ℂ) * P) x) y = r * quad (levi P x) y := by
  have e : levi (C (r : ℂ) * P) x = (r : ℂ) • levi P x := by
    ext i j : 1
    simp only [levi, of_apply, tangL_scale, tang_scale, map_mul, ev_C,
      Matrix.smul_apply, smul_eq_mul]
  rw [e, quad, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, quad]

theorem rescale_curvature {P : Poly D} {δ : ℝ} (d : 0 < δ)
    (h : ∀ x y, FramePair x y → -(1 + δ) ≤ quad (levi P x) y) :
    Curvature (C (((1 + δ)⁻¹ : ℝ) : ℂ) * P) := by
  intro x hx y hy
  by_cases zero : y = 0
  · simp [zero, quad]
  have pos := Matrix.dotProduct_star_self_pos_iff.mpr zero
  obtain ⟨p, q⟩ := Complex.pos_iff.mp pos
  let r := Real.sqrt (star y ⬝ᵥ y).re
  have rp : 0 < r := Real.sqrt_pos.mpr p
  have sqr : r ^ 2 = (star y ⬝ᵥ y).re := Real.sq_sqrt p.le
  have unit : FramePair x (r⁻¹ • y) := by
    refine ⟨hx, by rw [dotProduct_smul, hy, smul_zero], ?_⟩
    have eq : ((star y ⬝ᵥ y).re : ℂ) = star y ⬝ᵥ y := Complex.ext rfl q
    rw [star_smul, star_trivial, smul_dotProduct, dotProduct_smul, smul_smul, ← sq,
      inv_pow, sqr, ← Complex.coe_smul, smul_eq_mul, Complex.ofReal_inv, eq]
    exact inv_mul_cancel₀ pos.ne'
  have low := h x _ unit
  rw [quad_scale, inv_pow, sqr, inv_mul_eq_div, le_div_iff₀ p] at low
  rw [levi_scale, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 1 + δ)]
  linarith

end SphereCalculus

#print axioms SphereCalculus.levi_scale
#print axioms SphereCalculus.rescale_curvature
