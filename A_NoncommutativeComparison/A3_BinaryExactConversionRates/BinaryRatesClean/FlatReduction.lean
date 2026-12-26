import FieldOps

noncomputable section
namespace SphereCalculus
open MvPolynomial Matrix
set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D]

theorem radial_tang (i : D) (f : Poly D) :
    rz (tang i f) = tang i (rz f) - X (Sum.inl i) * rb f := by
  classical
  have e : rz (X (Sum.inl i)) = X (Sum.inl i) := by
    simp [rz, dz, pderiv_X, Pi.single_apply]
  rw [tang, rz_sub, rz_mul, e, rz_rb, tang, db_rz]
  ring

theorem flat_term (i : D) (f : Poly D) :
    dualTerm i 0 (tang i f) =
      -dz i (db i f) + rb f + X (Sum.inl i) * dz i (rb f) +
      X (Sum.inr i) * tang i (rz f) - (X (Sum.inr i) * X (Sum.inl i)) * rb f +
      ((Fintype.card D - 1 : ℕ) : Poly D) * (X (Sum.inr i) * tang i f) := by
  have a : dz i (tang i f) = dz i (db i f) -
      (rb f + X (Sum.inl i) * dz i (rb f)) := by
    rw [tang, dz, map_sub, pderiv_mul, pderiv_X_self, one_mul]
    rfl
  have b : tangL i (0 : Poly D) = 0 := by simp [tangL, dz, rz]
  rw [dualTerm, b, tangL, a, radial_tang]
  ring

theorem flat_sphere (f : Poly D) {z : D → ℂ} (hz : star z ⬝ᵥ z = 1) :
    ev z (sphereLap 0 f) =
      -ev z (flatLap f) + Fintype.card D * ev z (rb f) + ev z (rz (rb f)) - ev z (rb f) := by
  have row (g : Poly D) : ev z (∑ i, X (Sum.inr i) * tang i g) = 0 := by
    simp only [map_sum, map_mul, ev, eval_X, Sum.elim_inr]
    exact row_zero g hz
  have rad : ev z (∑ i : D, X (Sum.inr i) * X (Sum.inl i)) = 1 := by
    simp only [map_sum, map_mul, ev, eval_X, Sum.elim_inr, Sum.elim_inl]
    exact hz
  simp only [sphereLap, divTerm, grad, flat_term, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, map_add, map_sub, map_add, row, map_mul, rad,
    map_mul, row, map_add, map_add, map_neg, map_mul, map_natCast, add_zero, one_mul,
    mul_zero, add_zero]
  rfl

theorem sphere_lower [Nonempty D] {m n : ℕ} {f : Poly D} (h : BiOrder (n+m) n f)
    {z : D → ℂ} (hz : star z ⬝ᵥ z = 1) :
    ev z (sphereLap 0 f) =
      ((n : ℂ) * ((m : ℂ) + n + ((Fintype.card D - 1 : ℕ) : ℂ))) * ev z f -
        ev z (flatLap f) := by
  have c : rz (n : Poly D) = 0 := by
    rw [← map_natCast (C : ℂ →+* Poly D)]
    simp [rz, dz]
  have d : 1 ≤ Fintype.card D := Fintype.card_pos
  rw [flat_sphere f hz, h.2, rz_mul, c, zero_mul, zero_add, h.1, Nat.cast_sub d]
  simp only [map_mul, map_add, map_natCast, Nat.cast_add, Nat.cast_one]
  ring

end SphereCalculus

#print axioms SphereCalculus.radial_tang
#print axioms SphereCalculus.flat_term
#print axioms SphereCalculus.flat_sphere
#print axioms SphereCalculus.sphere_lower
