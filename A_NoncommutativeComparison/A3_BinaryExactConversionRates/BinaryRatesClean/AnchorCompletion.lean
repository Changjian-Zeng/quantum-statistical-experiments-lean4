import AnchorDifference
import AnchorReal
import AnchorCompletionLift

namespace AnchorRates
open scoped NNReal
universe u

theorem completion_ring (B : Type u) [CommSemiring B] [Algebra ℝ≥0 B] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra ℝ A) (f : B →+* A),
      (∀ x y, f x = f y → ∃ z, x + z = y + z) ∧
      (∀ a : A, ∃ x y : B, a = f x - f y) ∧
      (∀ (c : ℝ≥0) (x : B), f (c • x) = (c : ℝ) • f x) := by
  obtain ⟨A, ringA, f, span, cancel⟩ := difference_ring B
  obtain ⟨algA, scale⟩ := real_structure f
  exact ⟨A, ringA, algA, f, cancel, span, scale⟩

theorem completion_anchor {B : Type u} [CommSemiring B] [Algebra ℝ≥0 B]
    (ν : B →+* ℝ) (sc : ∀ (c : ℝ≥0) (x : B), ν (c • x) = (c : ℝ) * ν x) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra ℝ A) (f : B →+* A) (τ : A →ₐ[ℝ] ℝ),
      (∀ x y, f x = f y → ∃ z, x + z = y + z) ∧
      (∀ a : A, ∃ x y : B, a = f x - f y) ∧
      (∀ (c : ℝ≥0) (x : B), f (c • x) = (c : ℝ) • f x) ∧
      (∀ x, τ (f x) = ν x) := by
  obtain ⟨A, ringA, algA, f, cancel, span, scale⟩ := completion_ring B
  obtain ⟨τ, eq⟩ := completion_lift f cancel span scale ν sc
  exact ⟨A, ringA, algA, f, τ, cancel, span, scale, eq⟩

end AnchorRates

#print axioms AnchorRates.completion_ring
#print axioms AnchorRates.completion_anchor
