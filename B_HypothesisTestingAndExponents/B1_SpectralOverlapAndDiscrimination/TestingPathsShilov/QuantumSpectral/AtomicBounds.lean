import QuantumSpectral.TracelessNet
import QuantumSpectral.UniformSupport

/-! Quantitative support bounds for a single finite prior covering all tensor lengths. -/
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius

variable {K : Type} {m : ℕ}

theorem additive_support (A : K → Space m) {C : Space m} {R ε : ℝ}
    (hR : 0 < R) (he : 0 < ε)
    (ha : ∀ x, (A x).PosSemidef) (upper : ∀ x, ‖A x‖ ≤ R)
    (hc : C.PosSemidef) (h : TrialMax A C) :
    ∃ k : ℕ, (k : ℝ) ≤ (1+2*R/ε)^(m^2-1) ∧
      Supports k (fun x => A x + ε • (1 : Space m)) C := by
  obtain ⟨x, _⟩ := h _ _ (empty_trial m)
  have : Nonempty K := ⟨x⟩
  obtain ⟨s, bound, net⟩ := additive_net A hR he (fun i => (ha i).isHermitian) upper
  exact ⟨s.card, bound, from_cross_net ha
    (fun i => (ha i).add (PosSemidef.one.smul he.le)) hc s net h⟩

theorem interior_support (A : K → Space m) {C : Space m} {δ R t : ℝ}
    (hd : 0 < δ) (hR : 0 < R) (ht : 0 < t) (lt : t < 1)
    (ha : ∀ x, (A x).PosSemidef) (low : ∀ x, δ • (1 : Space m) ≤ A x)
    (upper : ∀ x, ‖A x‖ ≤ R)
    (hc : C.PosSemidef) (h : TrialMax A C) :
    ∃ k : ℕ, (k : ℝ) ≤ (1+2*R*t/((1-t)*δ))^(m^2-1) ∧ Supports k A (t • C) := by
  obtain ⟨x, _⟩ := h _ _ (empty_trial m)
  have : Nonempty K := ⟨x⟩
  obtain ⟨s, bound, net⟩ := traceless_net A hd hR ht lt ha low upper
  exact ⟨s.card, bound, from_order_net ha hc ht.le s net h⟩

end QuantumSpectral
