import Mathlib

namespace AnchorRates
open scoped NNReal

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]

theorem completion_lift (f : B →+* A)
    (cancel : ∀ x y, f x = f y → ∃ z, x + z = y + z)
    (span : ∀ a : A, ∃ x y : B, a = f x - f y)
    (scale : ∀ (c : ℝ≥0) (x : B), f (c • x) = (c : ℝ) • f x)
    (ν : B →+* ℝ) (sc : ∀ (c : ℝ≥0) (x : B), ν (c • x) = (c : ℝ) * ν x) :
    ∃ τ : A →ₐ[ℝ] ℝ, ∀ x, τ (f x) = ν x := by
  choose x y eq using span
  let g (a : A) := ν (x a) - ν (y a)
  have val (a : A) (s t : B) (h : a = f s - f t) : g a = ν s - ν t := by
    have e : f (x a + t) = f (s + y a) := by
      rw [map_add, map_add]
      exact sub_eq_sub_iff_add_eq_add.mp ((eq a).symm.trans h)
    obtain ⟨z, hz⟩ := cancel _ _ e
    have p := congrArg ν hz
    simp only [map_add, add_left_inj] at p
    exact sub_eq_sub_iff_add_eq_add.mpr p
  have gf (s : B) : g (f s) = ν s := by
    rw [val _ s 0 (by rw [map_zero, sub_zero]), map_zero, sub_zero]
  have add (a b : A) : g (a + b) = g a + g b := by
    rw [val _ (x a + x b) (y a + y b) (by
      rw [map_add, map_add]
      linear_combination eq a + eq b), map_add, map_add]
    unfold g
    abel
  have mul (a b : A) : g (a * b) = g a * g b := by
    rw [val _ (x a * x b + y a * y b) (x a * y b + y a * x b) (by
      simp only [map_add, map_mul]
      exact (congrArg₂ (· * ·) (eq a) (eq b)).trans (by ring))]
    simp only [g, map_add, map_mul]
    ring
  have units (c : ℝ≥0) : g ((c : ℝ) • (1 : A)) = c := by
    have h := gf (c • (1 : B))
    rwa [scale, sc, map_one f, map_one ν, mul_one] at h
  have zero : g 0 = 0 := by simpa using gf 0
  have scal (c : ℝ) : g (c • (1 : A)) = c := by
    rcases le_total 0 c with h | h
    · exact units ⟨c, h⟩
    · have gneg : g ((-c) • (1 : A)) = -c := units ⟨-c, neg_nonneg.mpr h⟩
      have hsum := add (c • (1 : A)) ((-c) • (1 : A))
      rw [← add_smul, add_neg_cancel, zero_smul, zero, gneg] at hsum
      linarith
  refine ⟨{ toFun := g
            map_zero' := zero
            map_one' := by simpa using gf 1
            map_add' := add
            map_mul' := mul
            commutes' := ?_ }, gf⟩
  intro c
  change g (algebraMap ℝ A c) = c
  simpa only [Algebra.smul_def, mul_one] using scal c

end AnchorRates

#print axioms AnchorRates.completion_lift
