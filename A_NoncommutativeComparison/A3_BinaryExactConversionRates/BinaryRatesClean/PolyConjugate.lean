import Tangential

noncomputable section

namespace SphereCalculus

open MvPolynomial

variable {D : Type}

def conjPoly : Poly D →+* Poly D :=
  eval₂Hom (C.comp (starRingEnd ℂ)) (fun i => X i.swap)

theorem conjPoly_C (c : ℂ) : conjPoly (D := D) (C c) = C (star c) :=
  eval₂Hom_C _ _ _

theorem conjPoly_X (i : D ⊕ D) : conjPoly (X i) = X i.swap :=
  eval₂Hom_X' _ _ _

theorem ev_conj (z : D → ℂ) (f : Poly D) :
    ev z (conjPoly f) = star (ev z f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [conjPoly_C, ev, eval_C, eval_C]
  | add f g a b => rw [map_add, map_add, a, b, map_add, star_add]
  | mul_X f i a =>
    rw [map_mul, map_mul, a, conjPoly_X, map_mul, star_mul, mul_comm]
    cases i <;> simp [ev]

theorem db_conj (i : D) (f : Poly D) : db i (conjPoly f) = conjPoly (dz i f) := by
  unfold db dz
  induction f using MvPolynomial.induction_on with
  | C c => rw [conjPoly_C, pderiv_C, pderiv_C, map_zero]
  | add f g a b => rw [map_add, map_add, a, b, map_add, map_add]
  | mul_X f j a =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, a, conjPoly_X]
    by_cases e : j = Sum.inl i
    · rw [e, Sum.swap_inl, pderiv_X_self, pderiv_X_self, map_one]
    · have ne : j.swap ≠ Sum.inr i := by
        intro h
        exact e (by simpa using congrArg Sum.swap h)
      rw [pderiv_X_of_ne ne, pderiv_X_of_ne e, map_zero]

end SphereCalculus

#print axioms SphereCalculus.conjPoly
#print axioms SphereCalculus.conjPoly_C
#print axioms SphereCalculus.conjPoly_X
#print axioms SphereCalculus.ev_conj
#print axioms SphereCalculus.db_conj
