import AnchorCompletion

namespace AnchorRates
open scoped NNReal

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]

theorem completion_linear (f : B →+* A)
    (cancel : ∀ x y, f x = f y → ∃ z, x + z = y + z)
    (span : ∀ a : A, ∃ x y : B, a = f x - f y)
    (scale : ∀ (c : ℝ≥0) (x : B), f (c • x) = (c : ℝ) • f x)
    (D : B →+ ℝ) (sc : ∀ (c : ℝ≥0) (x : B), D (c • x) = (c : ℝ) * D x) :
    ∃ d : A →ₗ[ℝ] ℝ, ∀ x, d (f x) = D x := by
  choose x y eq using span
  let g (a : A) := D (x a) - D (y a)
  have val (a : A) (s t : B) (h : a = f s - f t) : g a = D s - D t := by
    have e : f (x a + t) = f (s + y a) := by
      rw [map_add, map_add]
      exact sub_eq_sub_iff_add_eq_add.mp ((eq a).symm.trans h)
    obtain ⟨z, hz⟩ := cancel _ _ e
    have p := congrArg D hz
    simp only [map_add, add_left_inj] at p
    exact sub_eq_sub_iff_add_eq_add.mpr p
  have gf (s : B) : g (f s) = D s := by
    rw [val _ s 0 (by rw [map_zero, sub_zero]), map_zero, sub_zero]
  have add (a b : A) : g (a + b) = g a + g b := by
    rw [val _ (x a + x b) (y a + y b) (by
      rw [map_add, map_add]
      linear_combination eq a + eq b), map_add, map_add]
    unfold g
    abel
  have nn (c : ℝ≥0) (a : A) : g ((c : ℝ) • a) = (c : ℝ) * g a := by
    rw [val _ (c • x a) (c • y a) (by
      rw [scale, scale, ← smul_sub, ← eq]), sc, sc, ← mul_sub, show g a = D (x a) - D (y a) from rfl]
  have zero : g 0 = 0 := by simpa using gf 0
  have scal (c : ℝ) (a : A) : g (c • a) = c * g a := by
    rcases le_total 0 c with h | h
    · exact nn ⟨c, h⟩ a
    · have gneg : g ((-c) • a) = (-c) * g a := nn ⟨-c, neg_nonneg.mpr h⟩ a
      have hsum := add (c • a) ((-c) • a)
      rw [← add_smul, add_neg_cancel, zero_smul, zero, gneg] at hsum
      linarith
  exact ⟨{ toFun := g, map_add' := add, map_smul' := scal }, gf⟩

theorem completion_deriv (f : B →+* A)
    (cancel : ∀ x y, f x = f y → ∃ z, x + z = y + z)
    (span : ∀ a : A, ∃ x y : B, a = f x - f y)
    (scale : ∀ (c : ℝ≥0) (x : B), f (c • x) = (c : ℝ) • f x)
    (μ : B →+* ℝ) (ν : A →ₐ[ℝ] ℝ) (eq : ∀ x, ν (f x) = μ x)
    (D : B →+ ℝ) (sc : ∀ (c : ℝ≥0) (x : B), D (c • x) = (c : ℝ) * D x)
    (rule : ∀ x y, D (x * y) = μ x * D y + D x * μ y) :
    ∃ d : A →ₗ[ℝ] ℝ, (∀ x, d (f x) = D x) ∧
      ∀ a b, d (a * b) = ν a * d b + d a * ν b := by
  obtain ⟨d, h⟩ := completion_linear f cancel span scale D sc
  refine ⟨d, h, fun a b => ?_⟩
  obtain ⟨x, y, rfl⟩ := span a
  obtain ⟨s, t, rfl⟩ := span b
  have mul (v w : B) : d (f v * f w) = μ v * D w + D v * μ w := by
    rw [← map_mul f, h, rule]
  simp only [sub_mul, mul_sub, map_sub, mul, h, eq]
  ring

end AnchorRates

#print axioms AnchorRates.completion_linear
#print axioms AnchorRates.completion_deriv
