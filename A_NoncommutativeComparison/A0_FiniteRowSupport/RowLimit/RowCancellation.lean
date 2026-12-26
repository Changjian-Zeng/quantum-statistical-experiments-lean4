import RowTotal
import Mathlib.Algebra.Group.Basic

noncomputable section
namespace RowCompare
set_option maxHeartbeats 1500000
variable {M : Type*} [Products M]
variable {x y p q d r s e : M}

structure Compatible (R : M → M → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c
  offset : ∀ {a b}, R a b → ∀ c, R (a+c) (b+c)
  mul : ∀ {a b}, R a b → ∀ c, R (a*c) (b*c)

variable {R : M → M → Prop}

def cancel (R : M → M → Prop) (a b : M) : Prop := ∃ c, R (a*c) (b*c)

theorem cancel_base (h : R x y) : cancel R x y := ⟨1,by simpa only [mul_one]⟩

theorem cancel_law (l : Compatible R) : Law (cancel R) := by
  constructor
  · exact fun _ => cancel_base (l.refl _)
  · rintro a b c ⟨d,h⟩ ⟨e,k⟩
    have i := l.mul h e
    have j := l.mul k d
    rw [mul_right_comm b] at i
    rw [mul_right_comm c] at j
    exact ⟨d*e,by rw [← mul_assoc,← mul_assoc]; exact l.trans i j⟩
  · rintro a b ⟨d,h⟩ c
    exact ⟨d,by rw [add_mul,add_mul]; exact l.offset h _⟩
  · intro a b c
    constructor
    · rintro ⟨d,h⟩
      exact ⟨c*d,by rwa [← mul_assoc,← mul_assoc]⟩
    rintro ⟨d,h⟩
    exact ⟨d,by rw [mul_right_comm a,mul_right_comm b]; exact l.mul h _⟩

theorem compare_total (l : Compatible R) (h : ¬ cancel R x y) :
    ∃ S : M → M → Prop, Law S ∧ R ≤ S ∧ ¬ S x y ∧ ∀ i j, S i j ∨ S j i := by
  obtain ⟨S,k,e,n,t⟩ := total (cancel_law l) h
  exact ⟨S,k,fun a b g => e a b (cancel_base g),n,t⟩

theorem order_product (l : Law R) (h : R x y) (k : R p q) : R (x*p) (y*q) := by
  refine l.trans ((l.scale p).mpr h) ?_
  rw [mul_comm y,mul_comm y]
  exact (l.scale _).mpr k

theorem order_power (l : Law R) (h : R x y) (n : ℕ) : R (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact l.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact order_product l ih h

theorem order_index (l : Law R) (h : R 1 x) {n m : ℕ} (e : n ≤ m) : R (x^n) (x^m) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [pow_add]
  simpa only [one_pow,mul_one] using order_product l (l.refl (x^n)) (order_power l h t)

theorem order_strict (l : Law R) (h : R 1 x) (ne : ¬ R x 1)
    {n m : ℕ} (e : R (x^n) (x^m)) : n ≤ m := by
  by_contra! g
  have a := l.trans (order_index l h (show m+1 ≤ n from g)) e
  rw [pow_succ,mul_comm] at a
  exact ne ((l.scale (x^m)).mp (by rw [one_mul]; exact a))

end RowCompare

#print axioms RowCompare.Compatible
#print axioms RowCompare.cancel
#print axioms RowCompare.cancel_base
#print axioms RowCompare.cancel_law
#print axioms RowCompare.compare_total
#print axioms RowCompare.order_product
#print axioms RowCompare.order_power
#print axioms RowCompare.order_index
#print axioms RowCompare.order_strict
