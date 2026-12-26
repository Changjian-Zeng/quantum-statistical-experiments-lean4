import SphereBase

noncomputable section
namespace SphereMoments
open Matrix QCert ExteriorPowers CircleLimits
open scoped ComplexOrder MatrixOrder

theorem gram_minimum {D : Type} [Fintype D] [DecidableEq D] {G : Sq D}
    (h : G.PosDef) {u : D → ℂ} (e : star u ⬝ᵥ u = 1) :
    ∃ v : D → ℂ, ‖star v ⬝ᵥ u‖^2 = 1 ∧ quad G v = (inverseForm G u)⁻¹ ∧
      ∀ w : D → ℂ, ‖star w ⬝ᵥ u‖^2 = 1 → quad G v ≤ quad G w := by
  have hp := inverse_pos h e
  let v := (inverseForm G u)⁻¹ • (G⁻¹ *ᵥ u)
  have hr : star (G⁻¹ *ᵥ u) ⬝ᵥ u = (inverseForm G u : ℂ) := by
    rw [star_mulVec, h.inv.1.eq, ← dotProduct_mulVec]
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]
      exact (Complex.nonneg_iff.mp (h.inv.posSemidef.dotProduct_mulVec_nonneg u)).2.symm
  have hv : star v ⬝ᵥ u = 1 := by
    unfold v
    rw [star_smul, star_trivial, smul_dotProduct, hr, ← Complex.coe_smul,
      smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
  have hm : quad G v = (inverseForm G u)⁻¹ := by
    have eq : G *ᵥ v = (inverseForm G u)⁻¹ • u := by
      unfold v
      rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv G
        ((Matrix.isUnit_iff_isUnit_det G).mp h.isUnit), one_mulVec]
    rw [quad, eq, dotProduct_smul, hv, ← Complex.coe_smul, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  refine ⟨v, by rw [hv, norm_one, one_pow], hm, ?_⟩
  intro w hw
  rw [hm, ← one_div, div_le_iff₀ hp, ← hw]
  exact inverse_cauchy h u w

end SphereMoments

#print axioms SphereMoments.gram_minimum
