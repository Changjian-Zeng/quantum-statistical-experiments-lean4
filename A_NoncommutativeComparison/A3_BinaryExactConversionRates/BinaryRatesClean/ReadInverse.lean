import ReadCriterion

noncomputable section
namespace CircleRead
open QCert Matrix RegularBridge ExteriorPowers
open scoped MatrixOrder ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] {A B : Sq D}

theorem inverse_order (a : A.PosDef) (b : B.PosDef)
    (e : ∀ x, inverseForm B x ≤ inverseForm A x) : A ≤ B := by
  apply read_le a.1 b.1
  intro x
  by_cases n : x = 0
  · simp [n]
  have p := (Complex.pos_iff.mp (a.dotProduct_mulVec_pos n)).1
  have q := (Complex.pos_iff.mp (b.dotProduct_mulVec_pos n)).1
  have ax : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [mulVec_mulVec, nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp a.isUnit),
      one_mulVec]
  have eq : inverseForm A (A *ᵥ x) = (star x ⬝ᵥ A *ᵥ x).re := by
    rw [← CircleLimits.inverse_eval a, ax]
  have low := pow_le_pow_left₀ p.le (Complex.re_le_norm (star x ⬝ᵥ A *ᵥ x)) 2
  have u := (low.trans (CircleLimits.inverse_cauchy b (A *ᵥ x) x)).trans
    (mul_le_mul_of_nonneg_left (e (A *ᵥ x)) q.le)
  rw [eq, sq] at u
  exact (mul_le_mul_iff_of_pos_right p).mp u

theorem inverse_unique (a : A.PosDef) (b : B.PosDef)
    (e : ∀ x, inverseForm A x = inverseForm B x) : A = B :=
  le_antisymm (inverse_order a b fun x => (e x).ge) (inverse_order b a fun x => (e x).le)

omit [DecidableEq D] in
theorem quad_unique (a : A.PosDef) (b : B.PosDef)
    (e : ∀ x, (star x ⬝ᵥ A *ᵥ x).re = (star x ⬝ᵥ B *ᵥ x).re) : A = B :=
  le_antisymm (read_le a.1 b.1 fun x => (e x).le) (read_le b.1 a.1 fun x => (e x).ge)

end CircleRead

#print axioms CircleRead.inverse_order
#print axioms CircleRead.inverse_unique
#print axioms CircleRead.quad_unique
