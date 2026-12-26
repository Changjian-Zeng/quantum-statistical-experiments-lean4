import FiniteSymbol
import OrderSpace
import BiLap
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

namespace SphereCalculus

open SphereMoments MvPolynomial MeasureTheory

variable {D : Type}

theorem conj_twice (f : Poly D) : conjPoly (conjPoly f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [conjPoly_C, conjPoly_C, star_star]
  | add f g a b => rw [map_add, map_add, a, b]
  | mul_X f i a => rw [map_mul, map_mul, a, conjPoly_X, conjPoly_X, Sum.swap_swap]

variable [Fintype D]

theorem kernel_conj (g : (D → ℂ) → ℝ) (n : ℕ) (z : D → ℂ) :
    conjPoly (KernelSymbol g n z) = KernelSymbol g n z := by
  have e : conjPoly (overlapPoly z) = overlapPoly z := by
    rw [overlapPoly, map_mul, conj_twice, mul_comm]
  rw [KernelSymbol, map_mul, map_pow, e, conjPoly_C, Complex.star_def, Complex.conj_ofReal]

theorem kernel_order (g : (D → ℂ) → ℝ) (n : ℕ) (z : D → ℂ) :
    Order 0 (KernelSymbol g n z) := by
  apply order_smul
  have e : charge (overlapPoly z) = 0 := by
    rw [charge, (overlap_bi z).1, (overlap_bi z).2, sub_self]
  rw [Order, Nat.cast_zero, zero_mul]
  induction n with
  | zero => simp [charge, rz, rb, dz, db]
  | succ n ih => rw [pow_succ, charge_mul, ih, e, mul_zero, zero_mul, add_zero]

variable {K : (D → ℂ) → Poly D} {P : Poly D}

theorem integral_submodule (h : Represents K P) (S : Submodule ℝ (Poly D))
    (a : ∀ z, K z ∈ S) : P ∈ S := by
  rw [← Submodule.Quotient.mk_eq_zero S, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  change (L.comp S.mkQ) P = 0
  rw [h]
  have e (z) : (L.comp S.mkQ) (K z) = 0 := by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr (a z),
      map_zero]
  simp only [e, integral_zero]

theorem sym_integral (h : Represents K P) (a : ∀ z, conjPoly (K z) = K z) :
    conjPoly P = P := by
  let S : Submodule ℝ (Poly D) :=
    { carrier := {f | conjPoly f = f}
      zero_mem' := map_zero _
      add_mem' := fun {f g} hf hg => (map_add conjPoly f g).trans (congrArg₂ (· + ·) hf hg)
      smul_mem' := by
        intro r f hf
        change conjPoly f = f at hf
        change conjPoly (r • f) = r • f
        rw [← Complex.coe_smul, ← C_mul', map_mul, conjPoly_C, Complex.star_def,
          Complex.conj_ofReal, hf] }
  exact integral_submodule h S a

theorem order_integral (h : Represents K P) (d : ∀ z, Order 0 (K z)) : Order 0 P :=
  integral_submodule h (orderSpace D 0) d

end SphereCalculus

#print axioms SphereCalculus.conj_twice
#print axioms SphereCalculus.kernel_conj
#print axioms SphereCalculus.kernel_order
#print axioms SphereCalculus.integral_submodule
#print axioms SphereCalculus.sym_integral
#print axioms SphereCalculus.order_integral
