import PowerMoment

noncomputable section
namespace SphereCalculus
open SphereMoments MeasureTheory

variable {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]

theorem power_indicator (a b : D → ℕ)
    (h : ∀ (v w : D → ℕ), ∑ j, v j ≠ ∑ j, w j →
      (∫ z, powerPair v w z ∂directions D) = 0) :
    (∫ z, powerPair a b z ∂directions D) =
      if a = b then (((Fintype.card D - 1).factorial : ℂ) * (∏ i, ((a i).factorial : ℂ))) /
        (((∑ i, a i) + Fintype.card D - 1).factorial : ℂ) else 0 := by
  by_cases s : ∑ j, a j = ∑ j, b j
  · exact power_moment a b s
  · have ne : a ≠ b := fun e => s (by rw [e])
    rw [ite_eq_right ne, h a b s]

omit [Nonempty D] in
theorem product_step (a : D → ℕ) (i : D) :
    (∏ j, (((a + Pi.single i 1 : D → ℕ) j).factorial : ℂ)) =
    ((a i : ℂ) + 1) * ∏ j, ((a j).factorial : ℂ) := by
  have e (j : D) : (((a + Pi.single i 1 : D → ℕ) j).factorial : ℂ) =
      (if j = i then (a i : ℂ) + 1 else 1) * ((a j).factorial : ℂ) := by
    by_cases h : j = i
    · subst j
      simp [Nat.factorial_succ]
    · simp [h]
  simp_rw [e]
  rw [Finset.prod_mul_distrib]
  simp

theorem factorial_step (a b : D → ℕ) (i : D)
    (h : ∀ (v w : D → ℕ), ∑ j, v j ≠ ∑ j, w j →
      (∫ z, powerPair v w z ∂directions D) = 0) :
    (b i : ℂ) * (∫ z, powerPair a (b - Pi.single i 1) z ∂directions D) =
      (((Fintype.card D - 1 : ℕ) : ℂ) + ((∑ j, b j : ℕ) : ℂ)) *
        ∫ z, powerPair (a + Pi.single i 1) b z ∂directions D := by
  rw [power_indicator _ _ h, power_indicator _ _ h]
  by_cases e : a + Pi.single i 1 = b
  · subst b
    have d : 0 < Fintype.card D := Fintype.card_pos
    have s : ∑ j, (a + Pi.single i 1 : D → ℕ) j = (∑ j, a j) + 1 := by
      simp [Finset.sum_add_distrib, Pi.single_apply]
    let N := (∑ j, a j) + Fintype.card D - 1
    have q : ((Fintype.card D - 1 : ℕ) : ℂ) + (((∑ j, a j) + 1 : ℕ) : ℂ) =
        ((N + 1 : ℕ) : ℂ) := by
      rw [← Nat.cast_add]
      congr 1
      unfold N
      omega
    have p : (∑ j, a j) + 1 + Fintype.card D - 1 = N + 1 := by unfold N; omega
    have u : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have can : a = a + Pi.single i 1 - Pi.single i 1 := by
      ext j
      exact (Nat.add_sub_cancel _ _).symm
    rw [ite_eq_left can, ite_eq_left rfl, s,
      product_step, q, p, Nat.factorial_succ, Nat.cast_mul, Pi.add_apply, Pi.single_eq_same,
      Nat.cast_add (a i), Nat.cast_one]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_div_mul_left _ _ u]
    ring
  · rw [ite_eq_right e, mul_zero]
    by_cases p : b i = 0
    · rw [p, Nat.cast_zero, zero_mul]
    · have ne : a ≠ b - Pi.single i 1 := by
        intro k
        apply e
        rw [k]
        ext j
        by_cases q : j = i
        · subst j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr p)
        · simp [q]
      rw [ite_eq_right ne, mul_zero]

end SphereCalculus

#print axioms SphereCalculus.power_indicator
#print axioms SphereCalculus.product_step
#print axioms SphereCalculus.factorial_step
