import Tangential

noncomputable section
namespace SphereCalculus
open MvPolynomial

variable {D : Type} [Fintype D]

theorem rb_mul (f g : Poly D) : rb (f * g) = rb f * g + f * rb g := by
  simp only [rb, db, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rz_mul (f g : Poly D) : rz (f * g) = rz f * g + f * rz g := by
  simp only [rz, dz, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tang_add (i : D) (f g : Poly D) : tang i (f + g) = tang i f + tang i g := by
  simp only [tang, rb, db, map_add, mul_add, Finset.sum_add_distrib]
  ring

theorem tang_mul (i : D) (f g : Poly D) :
    tang i (f * g) = tang i f * g + f * tang i g := by
  simp only [tang, db, pderiv_mul, rb_mul]
  ring

theorem tangL_add (i : D) (f g : Poly D) : tangL i (f + g) = tangL i f + tangL i g := by
  simp only [tangL, rz, dz, map_add, mul_add, Finset.sum_add_distrib]
  ring

theorem tangL_mul (i : D) (f g : Poly D) :
    tangL i (f * g) = tangL i f * g + f * tangL i g := by
  simp only [tangL, dz, pderiv_mul, rz_mul]
  ring

theorem tang_pow (i : D) (f : Poly D) (n : ℕ) :
    tang i (f^(n+1)) = ((n+1 : ℕ) : Poly D) * f ^ n * tang i f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), tang_mul, ih, pow_succ]
    simp only [Nat.cast_succ]
    ring

theorem tang_X (i j : D) : tang i (X (Sum.inl j)) = 0 := by
  classical
  simp [tang, rb, db, pderiv_X]

theorem tangL_Xbar (i j : D) : tangL i (X (Sum.inr j)) = 0 := by
  classical
  simp [tangL, rz, dz, pderiv_X]

variable [DecidableEq D]

theorem tang_Xbar (i j : D) : tang i (X (Sum.inr j)) =
    (if i = j then 1 else 0) - X (Sum.inl i) * X (Sum.inr j) := by
  simp [tang, rb, db, pderiv_X, Pi.single_apply, eq_comm]

theorem tangL_X (i j : D) : tangL i (X (Sum.inl j)) =
    (if i = j then 1 else 0) - X (Sum.inr i) * X (Sum.inl j) := by
  simp [tangL, rz, dz, pderiv_X, Pi.single_apply, eq_comm]

end SphereCalculus

#print axioms SphereCalculus.rb_mul
#print axioms SphereCalculus.rz_mul
#print axioms SphereCalculus.tang_add
#print axioms SphereCalculus.tang_mul
#print axioms SphereCalculus.tangL_add
#print axioms SphereCalculus.tangL_mul
#print axioms SphereCalculus.tang_pow
#print axioms SphereCalculus.tang_X
#print axioms SphereCalculus.tangL_Xbar
#print axioms SphereCalculus.tang_Xbar
#print axioms SphereCalculus.tangL_X
