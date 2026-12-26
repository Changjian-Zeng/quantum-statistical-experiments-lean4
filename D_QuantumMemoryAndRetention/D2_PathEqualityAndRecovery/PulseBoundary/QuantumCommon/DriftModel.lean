import QuantumCommon.DriftCubic
import QuantumCommon.DriftShape

noncomputable section
namespace QuantumCommon
open Real

/-- A regularized model and its vertical derivative. -/
structure DriftModel (G D : ℝ → ℝ → ℝ → ℝ) (V r ρ R μ M N : ℝ) : Prop
    extends DriftEquation D V r ρ R μ M where
  gradient : ∀ u v t, |u-V| ≤ ρ → |v-V| ≤ ρ → |t-r| ≤ R →
    HasDerivAt (G u v) (D u v t) t
  upper : ∀ u v t, |u-V| ≤ ρ → |v-V| ≤ ρ → |t-r| ≤ R →
    ∃ d, HasDerivAt (D u v) d t ∧ d ≤ N

variable {G D : ℝ → ℝ → ℝ → ℝ} {V r ρ R μ M N a A w t f u v : ℝ}

theorem DriftModel.growth (h : DriftModel G D V r ρ R μ M N)
    (ht : |t-V| ≤ ρ) (hf : |f-V| ≤ ρ) (hu : |u-r| ≤ R) (hv : |v-r| ≤ R)
    (he : D t f u = 0) :
    μ/2*(v-u)^2 ≤ G t f v-G t f u ∧ G t f v-G t f u ≤ N/2*(v-u)^2 := by
  apply drift_quadratic_both hu hv (fun z => h.gradient t f z ht hf) _ he
  intro z hz
  obtain ⟨d,hd,h₁⟩ := h.vertical t f z ht hf hz
  obtain ⟨e,he,h₂⟩ := h.upper t f z ht hf hz
  exact ⟨d,hd,h₁,(hd.unique he).le.trans h₂⟩

theorem DriftModel.cubic (h : DriftModel G D V r ρ R μ M N)
    (ht : |t-V| ≤ ρ) (hf : |f-V| ≤ ρ) (hu : |u-r| ≤ R) (hv : |v-r| ≤ R)
    (he : D t f u = 0) (hw : 0 < w) (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hμ : 0 ≤ μ) (hN : 0 ≤ N) (h₁ : a/w^2 ≤ G t f u) (h₂ : G t f u ≤ A/w^2) :
    driftLower a μ * ((v-u)^2/w + |v-u|^3) ≤
      G t f v*√(G t f v) - G t f u*√(G t f u) ∧
    G t f v*√(G t f v) - G t f u*√(G t f u) ≤
      driftUpper A N * ((v-u)^2/w + |v-u|^3) := by
  obtain ⟨hl,hh⟩ := h.growth ht hf hu hv he
  exact ⟨drift_cubic_lower hw ha hμ h₁ hl,drift_cubic_upper hw hA hN
    (le_trans (by positivity) h₁) (sub_nonneg.mp (le_trans (by positivity) hl)) h₂ hh⟩

end QuantumCommon
