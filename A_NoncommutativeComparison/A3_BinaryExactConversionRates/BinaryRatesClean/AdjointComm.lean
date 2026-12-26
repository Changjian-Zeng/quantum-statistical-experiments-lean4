import TangentComm
import ChargeShift

noncomputable section
namespace SphereCalculus
open MvPolynomial

variable {D : Type} [Fintype D]

theorem tang_sub (i : D) (f g : Poly D) : tang i (f - g) = tang i f - tang i g := by
  simp only [tang, rb_sub, db, map_sub]
  ring

theorem tang_neg (i : D) (f : Poly D) : tang i (-f) = -tang i f := by
  simp [tang, db, rb, Finset.sum_neg_distrib]
  ring

theorem tang_natCast (i : D) (n : ℕ) : tang i (n : Poly D) = 0 := by
  rw [← map_natCast (C : ℂ →+* Poly D)]
  simp [tang, db, rb]

variable [DecidableEq D]

theorem adjoint_comm (i j : D) (P f : Poly D) :
    tang i (dualTerm j P f) - dualTerm j P (tang i f) =
      ((if i = j then 1 else 0) - X (Sum.inl i) * X (Sum.inr j)) *
        (charge f + ((Fintype.card D - 1 : ℕ) : Poly D) * f) - tang i (tangL j P) * f := by
  simp only [dualTerm, tang_sub, tang_add, tang_neg, tang_mul, tang_natCast, tang_Xbar]
  linear_combination tangL_comm i j f

theorem adjoint_grad [Nonempty D] {m : ℕ} {f : Poly D}
    (h : charge f = (m : Poly D) * f) (i j : D) (P : Poly D) :
    tang i (dualTerm j P (tang j f)) - dualTerm j P (tang i (tang j f)) =
      ((m : Poly D) + (Fintype.card D : Poly D)) *
        ((if i = j then 1 else 0) - X (Sum.inl i) * X (Sum.inr j)) * tang j f -
        tang i (tangL j P) * tang j f := by
  have d : 1 ≤ Fintype.card D := Fintype.card_pos
  rw [adjoint_comm, charge_eigen h, Nat.cast_sub d, Nat.cast_one, Nat.cast_succ]
  ring

end SphereCalculus

#print axioms SphereCalculus.tang_sub
#print axioms SphereCalculus.tang_neg
#print axioms SphereCalculus.tang_natCast
#print axioms SphereCalculus.adjoint_comm
#print axioms SphereCalculus.adjoint_grad
