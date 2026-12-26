import RadiusPoint
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

noncomputable section
namespace CommonForms
open WeakDual

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem character_of_point {x : A} {z : ℂ} (hz : z ∈ spectrum ℂ x) :
    ∃ f : A →ₐ[ℂ] ℂ, f x = z ∧ ∀ y, ‖f y‖ ≤ ‖y‖ := by
  obtain ⟨φ, hφ⟩ := CharacterSpace.mem_spectrum_iff_exists.mp hz
  exact ⟨CharacterSpace.equivAlgHom φ, hφ, fun y => radius_bound (AlgHom.apply_mem_spectrum φ y)⟩

theorem radius_character [Nontrivial A] (x : A) {r : ℝ} (hr : 0 < r)
    (p : ∀ n : ℕ, 0 < n → r^n ≤ ‖x^n‖) :
    ∃ f : A →ₐ[ℂ] ℂ, r ≤ ‖f x‖ ∧ ∀ y, ‖f y‖ ≤ ‖y‖ := by
  obtain ⟨z, hz, e⟩ := radius_point x
  obtain ⟨f, eq, bound⟩ := character_of_point hz
  exact ⟨f, by rw [eq, e]; exact radius_lower x hr p, bound⟩

end CommonForms
#print axioms CommonForms.character_of_point
#print axioms CommonForms.radius_character
