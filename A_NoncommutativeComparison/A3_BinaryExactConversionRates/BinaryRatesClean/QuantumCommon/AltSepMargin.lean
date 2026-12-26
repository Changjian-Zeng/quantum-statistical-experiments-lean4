import QuantumCommon.AltAugment
import QuantumCommon.AltSepStrict

noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G}

omit [Fintype I] in
theorem altSlack_add_margin (f : Sq I → ℝ) (d ρ δ : ℝ) :
    altSlack f d (ρ + δ) = altSlack f d ρ - (δ / d) • (1 : Sq I) := by
  simp only [altSlack, add_div, add_smul]
  abel

/-- Any strictly smaller margin can be prescribed before choosing the
    rational equality multipliers. -/
theorem altAugment_prescribed (u : WinFace X) (v : WinFace Y) (f : Sq (u.W × v.W) → ℝ)
    (hc : Continuous f)
    (hf : ∀ x y (a b : ℝ), a+b=1 → f (a • x + b • y) = a*f x + b*f y)
    {ρ ε : ℝ} (hρ : ρ < ε)
    (h : ∀ C ∈ altDomain u v, f C ≤ -ε) :
    ∃ w : AltRow u.W v.W → ℚ,
      (altSlack (altAugment u v f w) (Fintype.card u.W) ρ).PosDef := by
  let g (C) := f C + ρ
  have hg : ∀ x y (a b : ℝ), a+b=1 → g (a • x + b • y) = a*g x + b*g y := by
    intro x y a b hab
    simp only [g, hf x y a b hab, mul_add]
    linarith only [congrArg (fun r => r * ρ) hab]
  have hneg : ∀ C ∈ altDomain u v, g C < 0 := by
    intro C hC
    unfold g
    linarith only [h C hC, hρ]
  obtain ⟨w, δ, hδ, hp⟩ :=
    (altAugment_iff u v g (hc.add continuous_const) hg).mp hneg
  have hd : 0 < (Fintype.card u.W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hs : (altSlack (altAugment u v f w) (Fintype.card u.W) (ρ + δ)).PosSemidef := by
    apply (altSlack_iff _ (altAugment_line u v f hf w) hd _).mpr
    intro C hC
    have hh := (altSlack_iff _ (altAugment_line u v g hg w) hd _).mp hp C hC
    unfold altAugment g at hh
    unfold altAugment
    linarith only [hh]
  rw [altSlack_add_margin] at hs
  exact ⟨w, by simpa only [sub_add_cancel] using
    PosDef.posSemidef_add hs (PosDef.one.smul (div_pos hδ' hd))⟩

/-- One rational table keeps half of the margin and certifies an explicit
    strictly positive lower bound for the slack at zero. -/
theorem altAugment_half_margin (u : WinFace X) (v : WinFace Y) (f : Sq (u.W × v.W) → ℝ)
    (hc : Continuous f)
    (hf : ∀ x y (a b : ℝ), a+b=1 → f (a • x + b • y) = a*f x + b*f y)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ C ∈ altDomain u v, f C ≤ -ε) :
    ∃ w : AltRow u.W v.W → ℚ,
      (altSlack (altAugment u v f w) (Fintype.card u.W) (ε / 2)).PosDef ∧
      (altSlack (altAugment u v f w) (Fintype.card u.W) 0 -
        (ε / (2 * Fintype.card u.W)) • (1 : Sq (u.W × v.W))).PosDef := by
  obtain ⟨w, hw⟩ := altAugment_prescribed u v f hc hf (half_lt_self hε) h
  refine ⟨w, hw, ?_⟩
  rw [← div_div, ← altSlack_add_margin, zero_add]
  exact hw

end QuantumCommon

