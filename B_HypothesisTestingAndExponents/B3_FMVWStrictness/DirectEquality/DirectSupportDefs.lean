import QuantumSpectral.PathLoss

noncomputable section
namespace QuantumSpectral
open Matrix Set Filter
open scoped Topology

/-- For a nearby point Y the multiplier may depend on Y, but it is
independent of the degree of the polynomial tested on the two domains. -/
def LocalShift {m : ℕ} (A B : Set (Space m)) (a : ℝ) : Prop :=
  ∀ X : Space m, ∀ᶠ Y in 𝓝 X, ∃ u : Space m → ℂ, Poly u ∧ u Y ≠ 0 ∧
    ∀ Z, u Z ≠ 0 → ∀ t ∈ Icc (0:ℝ) 1,
      (Z ∈ A → (a:ℂ) • Z + (t:ℂ) • ((a:ℂ) • (X-Y)) ∈ A) ∧
      (Z ∈ B → (a:ℂ) • Z + (t:ℂ) • ((a:ℂ) • (X-Y)) ∈ B)

end QuantumSpectral
