import QuantumCommon.DriftModel

noncomputable section
namespace QuantumCommon
open Real

def driftFixed (p q x y V r δ L U w : ℝ) (z : ℝ → ℝ → ℝ) : Prop :=
  ∀ t f, stripZone V w t → stripZone V w f → ∀ v : ℝ, |v-r| ≤ δ →
    L*((v-z t f)^2/w+|v-z t f|^3) ≤
      stripCost p q x y v t f - stripCost p q x y (z t f) t f ∧
    stripCost p q x y v t f - stripCost p q x y (z t f) t f ≤
      U*((v-z t f)^2/w+|v-z t f|^3)

variable {p q x y V r δ L U w D : ℝ} {z : ℝ → ℝ → ℝ}

theorem driftFixed.shape (h : driftFixed p q x y V r δ L U w z) (hD : D/w ≤ δ) :
    driftShape p q x y V r D L U w z :=
  fun t f ht hf v hv => h t f ht hf v (hv.trans hD)

theorem drift_fixed_iff (hw : 0 < w) :
    driftFixed p q x y V r δ L U w z ↔ driftShape p q x y V r (δ*w) L U w z := by
  unfold driftFixed driftShape
  rw [mul_div_cancel_right₀ _ hw.ne']

theorem drift_models_fixed {G E : ℝ → ℝ → ℝ → ℝ} {ρ μ M N a A : ℝ}
    (h : DriftModel G E V r ρ δ μ M N)
    (hw : 0 < w) (hρ : 4*(1/w^2) ≤ ρ)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hμ : 0 ≤ μ) (hN : 0 ≤ N)
    (hz : ∀ t f, stripZone V w t → stripZone V w f →
      |z t f-r| ≤ δ ∧ E t f (z t f) = 0)
    (hG : ∀ t f, stripZone V w t → stripZone V w f →
      a/w^2 ≤ G t f (z t f) ∧ G t f (z t f) ≤ A/w^2)
    (hcost : ∀ t f, stripZone V w t → stripZone V w f → ∀ v, |v-r| ≤ δ →
      stripCost p q x y v t f = G t f v*√(G t f v)) :
    driftFixed p q x y V r δ (driftLower a μ) (driftUpper A N) w z := by
  intro t f ht hf v hv
  obtain ⟨hu,he⟩ := hz t f ht hf
  obtain ⟨h₁,h₂⟩ := hG t f ht hf
  rw [hcost t f ht hf v hv,hcost t f ht hf _ hu]
  exact h.cubic ((drift_zone hw ht).trans hρ) ((drift_zone hw hf).trans hρ)
    hu hv he hw ha hA hμ hN h₁ h₂

end QuantumCommon
