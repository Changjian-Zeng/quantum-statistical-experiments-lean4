import FieldLinear

noncomputable section

namespace SphereCalculus

open Matrix MvPolynomial SphereMoments CircleLimits

variable {D : Type} [Fintype D]

def wordPoly (m : ℕ) (j : (Fin m → D) → ℂ) : Poly D :=
  ∑ w, C (star (j w)) * ∏ i, X (Sum.inl (w i))

theorem word_ev (m : ℕ) (j : (Fin m → D) → ℂ) (z : D → ℂ) :
    ev z (wordPoly m j) = wordEval m j z := by
  simp only [wordPoly, map_sum, map_mul, ev_C, map_prod, ev_X]
  rfl

omit [Fintype D] in
theorem word_db_prod {I : Type*} (s : Finset I) (w : I → D) (i : D) :
    db i (∏ k ∈ s, X (Sum.inl (w k))) = 0 := by
  classical
  unfold db
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, pderiv_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, pderiv_mul, ih, pderiv_X_of_ne (by simp), zero_mul,
      mul_zero, zero_add]

theorem word_db (m : ℕ) (j : (Fin m → D) → ℂ) (i : D) : db i (wordPoly m j) = 0 := by
  rw [wordPoly, db, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [pderiv_C_mul, show pderiv (Sum.inr i) (∏ k, X (Sum.inl (w k)) : Poly D) = 0
    from word_db_prod Finset.univ w i, mul_zero]

theorem word_tang (m : ℕ) (j : (Fin m → D) → ℂ) (i : D) :
    tang i (wordPoly m j) = 0 := by
  simp [tang, rb, word_db]

theorem word_rz_prod {I : Type*} (s : Finset I) (w : I → D) :
    rz (∏ k ∈ s, X (Sum.inl (w k))) =
      (s.card : Poly D) * ∏ k ∈ s, X (Sum.inl (w k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rz, dz]
  | @insert j s hj ih =>
    have h : rz (X (Sum.inl (w j))) = X (Sum.inl (w j)) := by
      simp [rz, dz, pderiv_X, Pi.single_apply]
    rw [Finset.prod_insert hj, rz_mul, h, ih, Finset.card_insert_of_notMem hj, Nat.cast_succ]
    ring

theorem word_order (m : ℕ) (j : (Fin m → D) → ℂ) :
    BiOrder m 0 (wordPoly m j) := by
  refine ⟨?_, by simp [rb, word_db]⟩
  have add {I : Type} (s : Finset I) (f : I → Poly D) :
      rz (∑ i ∈ s, f i) = ∑ i ∈ s, rz (f i) := by
    simp only [rz, dz, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [wordPoly, add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [rz_mul, word_rz_prod Finset.univ w, Finset.card_univ, Fintype.card_fin,
    show rz (C (star (j w)) : Poly D) = 0 by simp [rz, dz]]
  ring

end SphereCalculus

#print axioms SphereCalculus.wordPoly
#print axioms SphereCalculus.word_ev
#print axioms SphereCalculus.word_db_prod
#print axioms SphereCalculus.word_db
#print axioms SphereCalculus.word_tang
#print axioms SphereCalculus.word_rz_prod
#print axioms SphereCalculus.word_order
