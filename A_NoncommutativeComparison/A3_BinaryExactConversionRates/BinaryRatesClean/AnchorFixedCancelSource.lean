import Mathlib

noncomputable section

open scoped NNReal

namespace AnchorRates

variable {B A : Type*} [CommSemiring B] [Algebra ℝ≥0 B] [CommRing A] [Algebra ℝ A]

def sourceCone (ν : A →ₐ[ℝ] ℝ) (f : B →+* A) (R : B → B → Prop) :
    Set ν.toLinearMap.ker :=
  {v | ∃ a b, R a b ∧ v.val = f b - f a}

def SourceBox (R : B → B → Prop) (u : ℝ → B) (x : B) : Prop :=
  ∃ a b : ℝ, R (u a) x ∧ R x (u b)

structure SourceOrder (R : B → B → Prop) (u : ℝ → B) : Prop where
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  add : ∀ {x y a b}, R x y → R a b → R (x+a) (y+b)
  scale : ∀ {x y}, R x y → ∀ a : ℝ≥0, R (a • x) (a • y)
  mul : ∀ {x y}, R x y → ∀ z, R (x*z) (y*z)
  zero : u 0 = 1
  shift : ∀ a b, u (a+b) = u a * u b
  mono : ∀ {s t}, s ≤ t → R (u s) (u t)
  reserve : ∀ k r : ℝ, 0 < k → 0 < r → ∃ C : ℝ≥0,
    R (u k + C • (1:B)) (1 + C • u r) ∧
    R (1 + C • (1:B)) (u (-k) + C • u r)

end AnchorRates

#print axioms AnchorRates.sourceCone
#print axioms AnchorRates.SourceBox
#print axioms AnchorRates.SourceOrder

