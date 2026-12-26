import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic

namespace QuantumSpectral
open WeakDual

/-- Clopen interpolation on the vanishing set of one element of a complex Banach algebra. -/
def CharacterInterpolation : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (u : A) (U : Set {φ : characterSpace ℂ A // φ u = 0}), IsClopen U →
    ∃ b : A, (∀ φ ∈ U, φ.val b = 0) ∧
      ∀ φ : {φ : characterSpace ℂ A // φ u = 0}, φ ∉ U → φ.val b = 1

end QuantumSpectral
