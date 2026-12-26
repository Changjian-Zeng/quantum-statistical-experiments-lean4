import Mathlib.Order.Zorn
import Mathlib.Algebra.Ring.Basic

noncomputable section
namespace RowCompare
set_option maxHeartbeats 1500000
class Products (M : Type*) extends CommMonoid M, AddCommSemigroup M, Distrib M

variable {M : Type*} [Products M]
variable {x y p q d r s e : M}

/-- Two evaluations and a nonzero divided difference of one formal positive polynomial. -/
inductive Span (x y : M) : M → M → M → Prop
  | var : Span x y x y 1
  | offset {p q d : M} : Span x y p q d → (c : M) → Span x y (p+c) (q+c) d
  | scale {p q d : M} : Span x y p q d → (c : M) → Span x y (c*p) (c*q) (c*d)
  | product {p q d r s e : M} : Span x y p q d → Span x y r s e →
      Span x y (p*r) (q*s) (d*r+q*e)

theorem multiply_step {p q d r s e a b c : M}
    (h : q*e+r*d = p*e+s*d) (k : b*e+r*c = a*e+s*c) :
    q*b*e+r*(d*a+q*c) = p*a*e+s*(d*a+q*c) := by
  calc
    _ = q * (b*e+r*c) + a * (r*d) := by simp only [mul_add]; ac_rfl
    _ = a * (q*e+r*d) + q * (s*c) := by rw [k]; simp only [mul_add]; ac_rfl
    _ = _ := by rw [h]; simp only [mul_add]; ac_rfl

theorem difference (u : Span x y p q d) : q*1+x*d = p*1+y*d := by
  induction u with
  | var => rw [add_comm]
  | @offset p q d u c ih =>
    calc
      _ = (q*1+x*d) + c*1 := by rw [add_mul]; ac_rfl
      _ = _ := by rw [ih,add_mul]; ac_rfl
  | @scale p q d u c ih =>
    calc
      _ = c * (q*1+x*d) := by rw [mul_add]; ac_rfl
      _ = _ := by rw [ih,mul_add]; ac_rfl
  | product _ _ ha hb => exact multiply_step ha hb

theorem exchange (u : Span x y p q d) (v : Span x y r s e) :
    q*e+r*d = p*e+s*d := by
  induction u with
  | var => simpa only [add_comm] using (difference v).symm
  | @offset p q d u c ih =>
    calc
      _ = (q*e+r*d) + c*e := by rw [add_mul]; ac_rfl
      _ = _ := by rw [ih,add_mul]; ac_rfl
  | @scale p q d u c ih =>
    calc
      _ = c * (q*e+r*d) := by rw [mul_add]; ac_rfl
      _ = _ := by rw [ih,mul_add]; ac_rfl
  | product _ _ ha hb => exact multiply_step ha hb

theorem reverse (u : Span y x p q d) :
    ∃ d', Span x y q p d' := by
  induction u with
  | var => exact ⟨1,.var⟩
  | offset _ c ih => obtain ⟨_,h⟩ := ih; exact ⟨_,h.offset c⟩
  | scale _ c ih => obtain ⟨_,h⟩ := ih; exact ⟨_,h.scale c⟩
  | product _ _ ha hb =>
    obtain ⟨_,h⟩ := ha
    obtain ⟨_,k⟩ := hb
    exact ⟨_,h.product k⟩

end RowCompare

#print axioms RowCompare.Span
#print axioms RowCompare.multiply_step
#print axioms RowCompare.difference
#print axioms RowCompare.exchange
#print axioms RowCompare.reverse
#print axioms RowCompare.Products
