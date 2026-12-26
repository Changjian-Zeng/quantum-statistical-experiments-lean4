import AxisSymbol

noncomputable section

namespace SphereCalculus

open Matrix MvPolynomial SphereMoments

variable {D : Type} [Fintype D]

def radiusPoly (D : Type) [Fintype D] : Poly D :=
  ∑ i : D, X (Sum.inr i) * X (Sum.inl i)

theorem radius_ev (z : D → ℂ) : ev z (radiusPoly D) = star z ⬝ᵥ z := by
  simp only [radiusPoly, map_sum, map_mul, ev_Xbar, ev_X, dotProduct, Pi.star_apply]

theorem radius_bi (D : Type) [Fintype D] : BiOrder 1 1 (radiusPoly D) := by
  classical
  have a (i : D) : dz i (radiusPoly D) = X (Sum.inr i) := by
    simp [radiusPoly, dz, pderiv_X, Pi.single_apply]
  have b (i : D) : db i (radiusPoly D) = X (Sum.inl i) := by
    simp [radiusPoly, db, pderiv_X, Pi.single_apply]
  simp only [BiOrder, rz, rb, a, b, Nat.cast_one, one_mul]
  exact ⟨Finset.sum_congr rfl fun _ _ => mul_comm _ _, rfl⟩

theorem overlap_bi (x : D → ℂ) : BiOrder 1 1 (overlapPoly x) := by
  classical
  have a : rb (linearPoly x) = 0 := by simp [rb, linear_db]
  have b : rz (conjPoly (linearPoly x)) = 0 := by
    simp [rz, linearPoly, map_sum, conjPoly_X, conjPoly_C, dz, pderiv_X]
  have c : rb (conjPoly (linearPoly x)) = conjPoly (linearPoly x) := by
    calc
      _ = conjPoly (rz (linearPoly x)) := by
        simp only [rb, db_conj, rz, map_sum, map_mul, conjPoly_X, Sum.swap_inl]
      _ = _ := by rw [linear_rz]
  simp only [BiOrder, overlapPoly, rz_mul, rb_mul, linear_rz, a, b, c, zero_mul,
    mul_zero, zero_add, add_zero, Nat.cast_one, one_mul, and_self]

theorem drift_lift (x : D → ℂ) (m : ℕ) (j : (Fin m → D) → ℂ) :
    ∃ f : Poly D, BiOrder (1 + m) 1 f ∧
      ∀ z, star z ⬝ᵥ z = 1 → ev z f = driftEval x m j z := by
  refine ⟨(Fintype.card D : Poly D) * (radiusPoly D - overlapPoly x) * wordPoly m j, ?_, ?_⟩
  · have a : rz (Fintype.card D : Poly D) = 0 := by
      rw [← map_natCast (C : ℂ →+* Poly D)]
      simp [rz, dz]
    have b : rb (Fintype.card D : Poly D) = 0 := by
      rw [← map_natCast (C : ℂ →+* Poly D)]
      simp [rb, db]
    constructor
    · rw [rz_mul, rz_mul, a, rz_sub, (radius_bi D).1, (overlap_bi x).1,
        (word_order m j).1, Nat.cast_add]
      ring
    · rw [rb_mul, rb_mul, b, rb_sub, (radius_bi D).2, (overlap_bi x).2,
        (word_order m j).2, Nat.cast_zero]
      ring
  · intro z hz
    rw [← drift_field]
    change _ = ev z (driftPoly x m j)
    simp only [driftPoly, map_mul, map_sub, radius_ev, hz, map_one]

end SphereCalculus

#print axioms SphereCalculus.radiusPoly
#print axioms SphereCalculus.radius_ev
#print axioms SphereCalculus.radius_bi
#print axioms SphereCalculus.overlap_bi
#print axioms SphereCalculus.drift_lift
