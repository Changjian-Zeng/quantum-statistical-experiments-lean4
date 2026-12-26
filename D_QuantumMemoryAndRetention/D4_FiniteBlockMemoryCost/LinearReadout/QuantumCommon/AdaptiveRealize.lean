import QuantumCommon.UnequalRealize
import QuantumCommon.AdaptiveSource
import QuantumCommon.AdaptiveClipSum

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type} {δ : ℝ}

variable {I : Type} [Fintype I]

/-- The same isometries realize all the prescribed masses at all test thresholds. -/
theorem adaptive_realize (W : Fin d → Fin d → Prop) [DecidableRel W]
    (D : Matrix (Fin d) (Fin d) ℂ) (α β : Fin d → Fin d → I → ℝ)
    (hm : (∑ i, ∑ j, if W i j then ‖D i j‖^2 else 0) ≤ (1/32:ℝ)^2)
    (ht : ∀ i j, W i j → (∀ l, 0 ≤ α i j l) ∧ (∀ l, 0 ≤ β i j l) ∧
      (∑ l, α i j l) ≤ adaptiveLeft W D i j ∧ (∑ l, β i j l) ≤ adaptiveRight W D i j ∧
      (∑ l, Real.sqrt (α i j l * β i j l)) = ‖D i j‖) :
    ∃ V : Fin d → Fin d → Matrix (I ⊕ Fin 2) (Fin 2) ℂ, (∀ i j, (V i j)ᴴ * V i j = 1) ∧
      ∀ i j, W i j → ∀ p q u, 0 ≤ p → 0 ≤ q → 0 ≤ u →
      principalRisk (adaptiveLeft W D i j) (adaptiveRight W D i j) (D i j) p q (V i j) u =
        readoutRisk (fun l => p * α i j l) (fun l => q * β i j l) u := by
  obtain ⟨hl,hr,_,_,hc⟩ := adaptive_balance W D hm
  have h (i j : Fin d) : ∃ T : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Tᴴ * T = 1 ∧
      (W i j → ∀ p q u, 0 ≤ p → 0 ≤ q → 0 ≤ u →
       principalRisk (adaptiveLeft W D i j) (adaptiveRight W D i j) (D i j) p q T u =
        readoutRisk (fun l => p * α i j l) (fun l => q * β i j l) u) := by
    by_cases hw : W i j
    · have hn : 0 < d := Nat.zero_lt_of_lt i.isLt
      have h₀ : 0 < 1/(16*(d:ℝ)) := by positivity
      obtain ⟨ha,hb,hx,hy,hf⟩ := ht i j hw
      obtain ⟨V,hv,_,_,he⟩ := unequal_realize (α i j) (β i j)
        (h₀.trans_le (hl i j)) (h₀.trans_le (hr i j)) (hc i j hw) ha hb hx hy hf
      exact ⟨V,hv,fun _ => he⟩
    · obtain ⟨T,hT⟩ := trivial_readout I
      exact ⟨T,hT,fun h' => (hw h').elim⟩
  choose V hv he using h
  exact ⟨V,hv,he⟩

end QuantumCommon
