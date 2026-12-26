import QuantumCommon.AdaptiveRealize

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

def cappedRisk (s t h p q : ℝ) (A B r : I → ℝ) (u : ℝ) :=
  readoutRisk (fun i => p * (A i + h * r i / t)) (fun i => q * (B i + h * r i / s)) u

theorem adaptive_clipped (A B r : I → ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hc : 4 * ‖c‖^2 ≤ s*t) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (he : ∀ i, A i * B i = (r i)^2) (hr : ∀ i, 0 ≤ r i) (hw : ∑ i, r i = ‖c‖) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧ ∀ p q u, 0 ≤ p → 0 ≤ q → 0 ≤ u →
      principalRisk s t c p q V u ≤ cappedRisk s t ‖c‖ p q A B r u := by
  obtain ⟨α,β,hα,hβ,hx,hy,hf,h₁,h₂⟩ :=
    adaptive_clip_sum A B r ha hb he hr hw hs ht (by linarith [sq_nonneg ‖c‖])
  obtain ⟨V,hv,_,_,h⟩ := unequal_realize α β hs ht hc hα hβ hx hy hf
  refine ⟨V,hv,?_⟩
  intro p q u hp hq hu
  refine le_trans (le_of_eq (h p q u hp hq hu)) ?_
  exact Finset.sum_le_sum fun i _ => min_le_min (mul_le_mul_of_nonneg_left (h₁ i) hp)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ i) hq) hu)

end QuantumCommon
