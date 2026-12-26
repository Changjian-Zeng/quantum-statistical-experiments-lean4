import PolynomialApprox

noncomputable section

namespace SphereMoments

open Matrix

theorem grade_uniform {D : Type} [Fintype D] [Nonempty D]
    {B : (D → ℂ) → ℝ} {m : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    {F T : E →ₗ[ℝ] FieldSpace D} {V : ℕ → Submodule ℝ (FieldSpace D)}
    (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (base : V 0 ≤ F.range)
    (lower : ∀ n, ∀ y ∈ V (n + 1), ∃ z,
      (((n : ℝ) + 1) * ((m : ℝ) + n + Fintype.card D)) • y - F z ∈ V n)
    (pert : ∀ z, ∀ δ : ℝ, 0 < δ → ∃ n, ∃ v ∈ V n,
      ∀ w, star w ⬝ᵥ w = 1 → ‖T z w - v w‖ ≤ δ) :
    FilteredRange B m F T V := by
  refine ⟨base, ?_, ?_⟩
  · intro n y hy
    obtain ⟨z, hz⟩ := lower n y hy
    have hd : 0 < (Fintype.card D : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨_, z, by positivity, hz⟩
  · intro z ε h
    obtain ⟨δ, hd, small⟩ := uniform_mass b p m ε h
    obtain ⟨n, v, hv, e⟩ := pert z δ hd
    exact ⟨n, v, hv, small (T z - v) e⟩

end SphereMoments

#print axioms SphereMoments.grade_uniform
