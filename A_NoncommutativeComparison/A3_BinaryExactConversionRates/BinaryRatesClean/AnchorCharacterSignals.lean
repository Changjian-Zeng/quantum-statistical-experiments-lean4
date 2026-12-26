import AnchorCharacterCases

noncomputable section
namespace AnchorRates
open Set
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [Algebra ℝ A] (ν : A →ₐ[ℝ] ℝ)

def Signals (S : Set A) (K : Set ν.toLinearMap.ker) (e w : ν.toLinearMap.ker) : Prop :=
  (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ 0 < ρ e.val ∧
    (∀ v ∈ K, 0 ≤ ρ v.val) ∧ ρ w.val ≤ 0) ∨
  (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ ρ e.val < 0 ∧
    (∀ v ∈ K, ρ v.val ≤ 0) ∧ 0 ≤ ρ w.val) ∨
  (∃ D : A →ₗ[ℝ] ℝ, D e.val = 1 ∧
    (∀ a b, D (a*b) = ν a * D b + D a * ν b) ∧
    (∀ v ∈ K, 0 ≤ D v.val) ∧ D w.val ≤ 0)

theorem signals_of_char (e : ν.toLinearMap.ker) (ℓ : ν.toLinearMap.ker →ₗ[ℝ] ℝ)
    (he : ℓ e = 1)
    (h : ∀ (a : A) (v : ν.toLinearMap.ker), ℓ (act ν a v) = ℓ (act ν a e) * ℓ v)
    {S : Set A} {K : Set ν.toLinearMap.ker}
    (hp : ∀ a ∈ S, 0 ≤ ℓ (act ν a e)) (hk : ∀ v ∈ K, 0 ≤ ℓ v)
    {w : ν.toLinearMap.ker} (hw : ℓ w ≤ 0) : Signals ν S K e w := by
  rcases character_cases ν e ℓ he h hp hk with ⟨ρ,p,q,g,c⟩|⟨ρ,p,q,g,c⟩|⟨D,p,q,g,c⟩
  · exact Or.inl ⟨ρ,p,q,g,c w hw⟩
  · exact Or.inr (Or.inl ⟨ρ,p,q,g,c w hw⟩)
  · exact Or.inr (Or.inr ⟨D,p,q,g,c w hw⟩)

end AnchorRates
#print axioms AnchorRates.Signals
#print axioms AnchorRates.signals_of_char