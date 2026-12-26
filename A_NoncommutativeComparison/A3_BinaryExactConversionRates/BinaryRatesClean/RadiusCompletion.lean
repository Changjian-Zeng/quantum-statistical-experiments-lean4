import RadiusCharacter
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

noncomputable section
namespace CommonForms
open UniformSpace
set_option maxHeartbeats 1200000

theorem completion_character {A : Type*} [SeminormedCommRing A] [NormedAlgebra ℂ A]
    (x : A) {r : ℝ} (hr : 0 < r) (h : ∀ n : ℕ, 0 < n → r^n ≤ ‖x^n‖) :
    ∃ f : A →ₐ[ℂ] ℂ, r ≤ ‖f x‖ ∧ ∀ y, ‖f y‖ ≤ ‖y‖ := by
  let e : A →ₐ[ℂ] Completion A :=
    { Completion.coeRingHom with commutes' := fun _ => rfl }
  have eq (y : A) : ‖e y‖ = ‖y‖ := Completion.norm_coe y
  have lower (n : ℕ) (hn : 0 < n) : r^n ≤ ‖(e x)^n‖ := by
    rw [← map_pow, eq]
    exact h n hn
  have pos : 0 < ‖e x‖ := hr.trans_le (by simpa only [pow_one] using lower 1 one_pos)
  have : Nontrivial (Completion A) := ⟨e x, 0, norm_pos_iff.mp pos⟩
  obtain ⟨f, hx, bound⟩ := radius_character (e x) hr lower
  exact ⟨f.comp e, hx, fun y => (bound (e y)).trans_eq (eq y)⟩

theorem seminorm_character {A : Type*} [CommRing A] [Algebra ℂ A]
    (p : RingSeminorm A) (sm : ∀ z : ℂ, ∀ x : A, p (z • x) ≤ ‖z‖ * p x)
    (x : A) {r : ℝ} (hr : 0 < r) (h : ∀ n : ℕ, 0 < n → r^n ≤ p (x^n)) :
    ∃ f : A →ₐ[ℂ] ℂ, r ≤ ‖f x‖ ∧ ∀ y, ‖f y‖ ≤ p y := by
  let : SeminormedCommRing A := { p.toSeminormedRing, ‹CommRing A› with }
  let : NormedAlgebra ℂ A := { ‹Algebra ℂ A› with norm_smul_le := sm }
  exact completion_character x hr h

end CommonForms
#print axioms CommonForms.completion_character
#print axioms CommonForms.seminorm_character
