import QuantumSpectral.CharacterQuotient

noncomputable section
namespace QuantumSpectral.Interpolation
open WeakDual
open scoped Classical

def FiberIdem {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (x : A) (U : Set (characterSpace ℂ A)) (z : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b : A, ‖a*a-a-(algebraMap ℂ A z - x)*b‖ < ε ∧
    ∀ φ : characterSpace ℂ A, φ x = z → φ a = (if φ ∈ U then 0 else 1)

def FiberStep : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (x : A) (U : Set (characterSpace ℂ A)), IsClopen U →
    (∀ z : ℂ, FiberIdem x U z) →
    ∃ b : A, IsIdempotentElem b ∧ (∀ φ ∈ U, φ b = 0) ∧
      ∀ φ : characterSpace ℂ A, φ ∉ U → φ b = 1
end QuantumSpectral.Interpolation
