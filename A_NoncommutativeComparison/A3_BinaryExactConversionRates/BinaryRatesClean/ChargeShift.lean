import TangentRules

noncomputable section
namespace SphereCalculus
open MvPolynomial

variable {D : Type} [Fintype D]

theorem charge_add (f g : Poly D) : charge (f + g) = charge f + charge g := by
  simp only [charge, rz, rb, dz, db, map_add, mul_add, Finset.sum_add_distrib]
  ring

theorem charge_mul (f g : Poly D) : charge (f * g) = charge f * g + f * charge g := by
  rw [charge, rz_mul, rb_mul, charge, charge]
  ring

theorem charge_X (i : D) : charge (X (Sum.inl i)) = X (Sum.inl i) := by
  classical
  simp [charge, rz, rb, dz, db, pderiv_X, Pi.single_apply]

theorem charge_Xbar (i : D) : charge (X (Sum.inr i)) = -X (Sum.inr i) := by
  classical
  simp [charge, rz, rb, dz, db, pderiv_X, Pi.single_apply, eq_comm]

theorem charge_tang_var (i : D) (k : D ⊕ D) :
    charge (tang i (X k)) = tang i (charge (X k)) + tang i (X k) := by
  classical
  cases k with
  | inl j =>
    rw [charge_X, tang_X]
    simp [charge, rz, rb, dz, db]
  | inr j =>
    have neg (f : Poly D) : tang i (-f) = -tang i f := by
      simp [tang, db, rb, Finset.sum_neg_distrib]
      ring
    have sub (f g : Poly D) : charge (f - g) = charge f - charge g := by
      simp only [charge, rz, rb, dz, db, map_sub, mul_sub, Finset.sum_sub_distrib]
      ring
    have c : charge (D := D) (if i = j then 1 else 0) = 0 := by
      split <;> simp [charge, rz, rb, dz, db]
    rw [charge_Xbar, neg, neg_add_cancel, tang_Xbar, sub, c, charge_mul, charge_X, charge_Xbar]
    ring

theorem charge_tang (i : D) (f : Poly D) :
    charge (tang i f) = tang i (charge f) + tang i f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [charge, tang, db, dz, rb, rz]
  | add f g a b =>
    rw [tang_add, charge_add, a, b, charge_add, tang_add]
    ring
  | mul_X f k a =>
    rw [tang_mul, charge_add, charge_mul, charge_mul, a, charge_tang_var,
      charge_mul, tang_add, tang_mul, tang_mul]
    ring

theorem charge_eigen {f : Poly D} {m : ℕ} (h : charge f = (m : Poly D) * f) (i : D) :
    charge (tang i f) = ((m + 1 : ℕ) : Poly D) * tang i f := by
  have c : tang i (m : Poly D) = 0 := by
    rw [← map_natCast (C : ℂ →+* Poly D)]
    simp [tang, db, rb]
  rw [charge_tang, h, tang_mul, c, Nat.cast_succ]
  ring

end SphereCalculus

#print axioms SphereCalculus.charge_add
#print axioms SphereCalculus.charge_mul
#print axioms SphereCalculus.charge_X
#print axioms SphereCalculus.charge_Xbar
#print axioms SphereCalculus.charge_tang_var
#print axioms SphereCalculus.charge_tang
#print axioms SphereCalculus.charge_eigen
