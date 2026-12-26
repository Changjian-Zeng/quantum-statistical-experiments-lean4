import QuantumCommon.ManyReadout
import QuantumCommon.LinearCost

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable [Fintype F] [DecidableEq F]

/-- One instrument, followed by a choice based only on the requested measurement. -/
def linearReadout (P Q : Matrix F F ℂ) (K : Fin d → Fin d → Matrix (Fin 2) F ℂ)
    (w : Fin d → F → ℂ) : Prop :=
  instrumentComplete K w ∧
  ∀ (I : Type) [Fintype I] (M : I → Matrix F F ℂ), (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
    ∃ V : Fin d → Fin d → Matrix (I ⊕ Fin 2) (Fin 2) ℂ, (∀ i j, (V i j)ᴴ * V i j = 1) ∧
    ∀ u, 0 ≤ u → readoutRisk (bornLaw P K w V) (bornLaw Q K w V) u ≤
      12424 * (d:ℝ) * readoutRisk (testRow M P) (testRow M Q) u

variable {J I : Type} [Fintype J] [Fintype I] [Nonempty I]
    {P Q : J → Matrix (Fin d) (Fin d) ℂ}
    {K : J → Fin d → Fin d → Matrix (Fin 2) (Fin d) ℂ}
    {w : J → Fin d → Fin d → ℂ} {f g : ℝ}

theorem linear_many (hd : 0 < d)
    (hp : ∀ j, (P j).PosSemidef) (hq : ∀ j, (Q j).PosSemidef)
    (ht : ∑ j, (P j).trace.re = 1) (ht' : ∑ j, (Q j).trace.re = 1)
    (hk : ∀ j, linearReadout (P j) (Q j) (K j) (w j))
    (hf : f ∈ Set.Icc 0 (1/(12424 * (d:ℝ))))
    (hg : g ∈ Set.Icc 0 (1/(12424 * (d:ℝ))))
    (M : J → I → Matrix (Fin d) (Fin d) ℂ)
    (hm : ∀ j i, (M j i).PosSemidef) (hs : ∀ j, ∑ i, M j i = 1) :
    ∃ V : J → Fin d → Fin d → Matrix (I ⊕ Fin 2) (Fin 2) ℂ,
      (∀ j a b, (V j a b)ᴴ * V j a b = 1) ∧
      ∃ k : I → (Fin 2 ⊕ J × pairIndex d I) → ℝ,
      (∀ i t, 0 ≤ k i t) ∧ (∀ t, ∑ i, k i t = 1) ∧
      (∀ i, ∑ t, k i t * riskPrivate 0 f
        (riskLabel (fun j => bornLaw (P j) (K j) (w j) (V j))) t =
          riskForget (fun j => testRow (M j) (P j)) i) ∧
      (∀ i, ∑ t, k i t * riskPrivate 1 g
        (riskLabel (fun j => bornLaw (Q j) (K j) (w j) (V j))) t =
          riskForget (fun j => testRow (M j) (Q j)) i) := by
  choose V hv hu using fun j => (hk j).2 I (M j) (hm j) (hs j)
  refine ⟨V,hv,?_⟩
  let X := fun j => bornLaw (P j) (K j) (w j) (V j)
  let Y := fun j => bornLaw (Q j) (K j) (w j) (V j)
  have hx : ∀ j t, 0 ≤ X j t := fun j => born_nonneg (hp j) _ _ _
  have hy : ∀ j t, 0 ≤ Y j t := fun j => born_nonneg (hq j) _ _ _
  have hx' : ∑ j, ∑ t, X j t = 1 :=
    (Finset.sum_congr rfl fun j _ => born_total (P j) (hk j).1 (hv j)).trans ht
  have hy' : ∑ j, ∑ t, Y j t = 1 :=
    (Finset.sum_congr rfl fun j _ => born_total (Q j) (hk j).1 (hv j)).trans ht'
  have hc := linear_factor hd
  obtain ⟨h₁,s₁⟩ := risk_private_prob 0 hc hf hx hx'
  obtain ⟨h₂,s₂⟩ := risk_private_prob 1 hc hg hy hy'
  obtain ⟨h₃,s₃⟩ := risk_forget_prob hp ht hm hs
  obtain ⟨h₄,s₄⟩ := risk_forget_prob hq ht' hm hs
  exact decision_compare h₁ h₂ h₃ h₄ (s₁.trans s₃.symm) (s₂.trans s₄.symm)
    (risk_failure hc hf hg hx hy hu)

end QuantumCommon
