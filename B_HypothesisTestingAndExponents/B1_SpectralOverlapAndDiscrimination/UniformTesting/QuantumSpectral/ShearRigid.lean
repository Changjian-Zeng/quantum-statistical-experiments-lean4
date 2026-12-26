import QuantumSpectral.ShearLower
import QuantumSpectral.ShearUpper
import QuantumSpectral.PhaseRigid

/-! Characterization of all minimal positive shear grids by their phases. -/
namespace QuantumSpectral

theorem shear_iff_moments {k n : ℕ} (p : Fin k → Circle) (w : Fin k → ℝ) (hw : Prior w) :
    MixedDom (shearFamily ∘ p) (1 : Space 2) n w ↔
    ∀ a : ℕ, a ≤ n → ∑ i, w i • ((p i : ℂ)^a) = (0 : ℂ)^a :=
  ⟨shear_moments p w hw, shear_from_moments p w hw⟩

theorem shear_rigid {n : ℕ} (p : Fin (n+1) → Circle) (w : Fin (n+1) → ℝ)
    (hw : Prior w) :
    MixedDom (shearFamily ∘ p) (1 : Space 2) n w ↔
    (∀ i, w i = ((↑(n+1) : ℝ))⁻¹) ∧
      ∀ i j, i ≠ j → (p i : ℂ)/(p j : ℂ) ≠ 1 ∧ ((p i : ℂ)/(p j : ℂ))^(n+1) = 1 :=
  (shear_iff_moments p w hw).trans (phase_rigid p w)

end QuantumSpectral
