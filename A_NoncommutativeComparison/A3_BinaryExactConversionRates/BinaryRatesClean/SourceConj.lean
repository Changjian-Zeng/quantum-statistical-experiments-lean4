import PureInput

noncomputable section
namespace ExteriorPowers
open Matrix QCert
open scoped ComplexOrder MatrixOrder

theorem source_conj {D : Type} [Fintype D] [DecidableEq D] {A : Sq D}
    (h : A.PosDef) (x : D → ℂ) :
    star (star x) ⬝ᵥ (((A⁻¹).map star) *ᵥ (star x)) =
      (((star x ⬝ᵥ (A⁻¹ *ᵥ x)).re) : ℂ) := by
  have e : (A⁻¹).map star = (A⁻¹)ᵀ := by
    change ((A⁻¹)ᴴ)ᵀ = (A⁻¹)ᵀ
    rw [h.inv.1.eq]
  rw [star_star, e, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  apply Complex.ext
  · rw [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    exact h.inv.1.im_star_dotProduct_mulVec_self x

theorem source_unit {D : Type} [Fintype D] (x : D → ℂ) (u : star x ⬝ᵥ x = 1) :
    star (star x) ⬝ᵥ star x = 1 := by
  rw [star_star, dotProduct_comm, u]

end ExteriorPowers
#print axioms ExteriorPowers.source_conj
#print axioms ExteriorPowers.source_unit
