import GramData

noncomputable section
namespace SphereMoments
open Matrix QCert ExteriorPowers CircleLimits
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem gram_sign {D : Type} [Fintype D] [DecidableEq D] {G A B : Sq D}
    (h : G.PosDef) (a : A.IsHermitian) (le : B ≤ A * G⁻¹ * A) (x : D → ℂ) :
    quad (invFirst G A) x ^ 2 ≤ inverseForm G x * quad (invSecond G A B) x := by
  let y := G⁻¹ *ᵥ x
  have pull (z : D → ℂ) : star x ⬝ᵥ (G⁻¹ *ᵥ z) = star y ⬝ᵥ z := by
    unfold y
    rw [star_mulVec, h.inv.1.eq, ← dotProduct_mulVec]
  have eq : G *ᵥ y = x := by
    unfold y
    rw [mulVec_mulVec, mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp h.isUnit),
      one_mulVec]
  have first : quad (invFirst G A) x = -(star y ⬝ᵥ (A *ᵥ y)).re := by
    rw [quad, invFirst, ← mulVec_mulVec, ← mulVec_mulVec, neg_mulVec,
      dotProduct_neg, Complex.neg_re, pull]
  have second : inverseForm G (A *ᵥ y) ≤ quad (invSecond G A B) x := by
    have aa : inverseForm G (A *ᵥ y) = quad (A * G⁻¹ * A) y := by
      rw [inverseForm, star_mulVec, a.eq, ← dotProduct_mulVec,
        quad, ← mulVec_mulVec, ← mulVec_mulVec]
    have b := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp le).dotProduct_mulVec_nonneg y)).1
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at b
    rw [quad, invSecond, ← mulVec_mulVec, ← mulVec_mulVec, pull, aa, quad]
    change _ ≤ (star y ⬝ᵥ ((A * G⁻¹ * A + A * G⁻¹ * A - B) *ᵥ y)).re
    rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, Complex.sub_re, Complex.add_re]
    linarith only [b]
  have c := inverse_cauchy h (A *ᵥ y) y
  rw [eq, show (star y ⬝ᵥ x).re = inverseForm G x from inverse_eval h x] at c
  have r := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (star y ⬝ᵥ (A *ᵥ y))) 2
  rw [sq_abs] at r
  rw [first, neg_sq]
  exact (r.trans c).trans (mul_le_mul_of_nonneg_left second
    (Complex.nonneg_iff.mp (h.inv.posSemidef.dotProduct_mulVec_nonneg x)).1)

end SphereMoments

#print axioms SphereMoments.gram_sign
