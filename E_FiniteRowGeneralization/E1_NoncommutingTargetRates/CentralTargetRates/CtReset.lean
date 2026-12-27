import CtResetWord

namespace CentralTargetRates
open Matrix QuantumCommon QCert BlockDiagMemory DirectionalCalibration Finset
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

variable {k : ℕ} {E : Fin k → Sq J} {d : Fin k → ℝ} {γ C : ℝ}
    {p : T → (Unit ⊕ T) → ℝ}

theorem word_absorption (hp : ∀ i, ∑ t, p i t = 1) (hu : IsUnit (Win p).det)
    (hC : 0 < C) (hP : ∀ t, ∑ i, ‖(Win p)⁻¹ t i‖ ≤ C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hd : ∀ j, 0 < d j)
    (ht : ∀ j, (E j).trace = (d j : ℂ)) (hs : ∀ j, (E j)ᴴ = E j)
    (he : ∀ j, E j * E j = E j)
    (A : T → Sq (Fin k → J)) (ρ : T → Fin k → Sq J)
    (hA : ∀ i, IsQuantumState (A i)) (hρ : ∀ i j, IsQuantumState (ρ i j))
    (h₁ : ∀ i, SlotTensor E * A i = A i) (h₂ : ∀ i j, E j * ρ i j = ρ i j)
    (h : ∀ i, ‖SlotTensor (ρ i) - A i‖ ≤ γ^k/((∏ j, d j)*C)) :
    Exact (fun i => diagLaw (p i) ⊗ₖ A i)
      (fun i => SlotTensor (fun j => LocalDepol γ ((d j)⁻¹ • E j) (ρ i j))) := by
  obtain ⟨hs',he',hτ,D,G,hD,hf,hF⟩ := depol_word hγ hγ' hd ht hs he
  have hρ' i : IsQuantumState (SlotTensor (ρ i)) := slot_tensor_state _ (hρ i)
  have h₂' i : SlotTensor E * SlotTensor (ρ i) = SlotTensor (ρ i) := by
    rw [slot_tensor_mul]
    simp only [h₂]
  have hh := reset_supported D G hA hρ' hp hu hC hP
    (Finset.prod_pos (fun i _ => hd i)) (pow_pos hγ k) (pow_le_one₀ hγ.le hγ'.le)
    hs' he' hτ hD hf h₁ h₂' h
  obtain ⟨Φ,hΦ⟩ := hh
  exact ⟨Φ,fun i => (hΦ i).trans (hF (ρ i))⟩

theorem word_threshold {D : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (hd : ∀ j, 0 < d j) (_hD : 0 < D) (hb : ∀ j, d j ≤ D) :
    (γ/D)^k / C ≤ γ^k/((∏ j, d j)*C) := by
  have hle : ∏ j, d j ≤ D^k := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := univ) (fun i _ => (hd i).le) (fun i _ => hb i))
  rw [div_pow,← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (pow_pos hγ _).le
    (mul_pos (prod_pos (fun i _ => hd i)) hC) (mul_le_mul_of_nonneg_right hle hC.le)

variable {I : Type} [Fintype I] [DecidableEq I] {X : T → Sq I}

theorem source_word_absorption (hx : ∀ i, IsQuantumState (X i)) (hi : Function.Injective X) :
    ∃ b : ℕ, 0 < b ∧ ∃ C : ℝ, 1 ≤ C ∧
    ∀ {k : ℕ} {E : Fin k → Sq J} {d : Fin k → ℝ} {γ D : ℝ},
    0 < γ → γ < 1 → 0 < D → (∀ j, 0 < d j) → (∀ j, d j ≤ D) →
    (∀ j, (E j).trace = (d j : ℂ)) → (∀ j, (E j)ᴴ = E j) → (∀ j, E j * E j = E j) →
    ∀ (A : T → Sq (Fin k → J)) (ρ : T → Fin k → Sq J),
    (∀ i, IsQuantumState (A i)) → (∀ i j, IsQuantumState (ρ i j)) →
    (∀ i, SlotTensor E * A i = A i) → (∀ i j, E j * ρ i j = ρ i j) →
    (∀ i, ‖SlotTensor (ρ i) - A i‖ ≤ (γ/D)^k / C) →
    Exact (fun i => tensorPowerMat (X i) b ⊗ₖ A i)
      (fun i => SlotTensor (fun j => LocalDepol γ ((d j)⁻¹ • E j) (ρ i j))) := by
  obtain ⟨b,hb,p,hp,hex,hu,C,hC,hP⟩ := invertible_report hx hi
  refine ⟨b,hb,C,hC,?_⟩
  intro k E d γ D hγ hγ' hD hd hb' ht hs he A ρ hA hρ h₁ h₂ h
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine exact_trans (exact_kron hex (exact_id A))
    (word_absorption hp.2.1 hu hc hP hγ hγ' hd ht hs he A ρ hA hρ h₁ h₂ ?_)
  exact fun i => (h i).trans (word_threshold hγ hc hd hD hb')

end CentralTargetRates
