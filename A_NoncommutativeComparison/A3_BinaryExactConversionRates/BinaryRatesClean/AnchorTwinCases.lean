import AnchorTwinTangent

namespace AnchorRates

variable {A : Type*} [CommRing A] [Algebra ℝ A] (p q : A →ₐ[ℝ] ℝ)

def TwinSignals (S : Set A) (K : Set (twin p q)) (e w : twin p q) : Prop :=
  (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ 0 < ρ e.val ∧
    (∀ v ∈ K, 0 ≤ ρ v.val) ∧ ρ w.val ≤ 0) ∨
  (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ ρ e.val < 0 ∧
    (∀ v ∈ K, ρ v.val ≤ 0) ∧ 0 ≤ ρ w.val) ∨
  (∃ (ν : A →ₐ[ℝ] ℝ) (D : A →ₗ[ℝ] ℝ), (ν = p ∨ ν = q) ∧ D e.val = 1 ∧
    (∀ a b, D (a * b) = ν a * D b + D a * ν b) ∧
    (∀ v ∈ K, 0 ≤ D v.val) ∧ D w.val ≤ 0)

theorem twin_character_cases (e : twin p q) (ℓ : twin p q →ₗ[ℝ] ℝ) (he : ℓ e = 1)
    (h : ∀ (a : A) (v : twin p q), ℓ (twinAct p q a v) = ℓ (twinAct p q a e) * ℓ v)
    {S : Set A} {K : Set (twin p q)}
    (hp : ∀ a ∈ S, 0 ≤ ℓ (twinAct p q a e)) (hk : ∀ v ∈ K, 0 ≤ ℓ v) :
    (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ 0 < ρ e.val ∧
      (∀ v ∈ K, 0 ≤ ρ v.val) ∧ (∀ w : twin p q, ℓ w ≤ 0 → ρ w.val ≤ 0)) ∨
    (∃ ρ : A →ₐ[ℝ] ℝ, (∀ a ∈ S, 0 ≤ ρ a) ∧ ρ e.val < 0 ∧
      (∀ v ∈ K, ρ v.val ≤ 0) ∧ (∀ w : twin p q, ℓ w ≤ 0 → 0 ≤ ρ w.val)) ∨
    (∃ (ν : A →ₐ[ℝ] ℝ) (D : A →ₗ[ℝ] ℝ), (ν = p ∨ ν = q) ∧ D e.val = 1 ∧
      (∀ a b, D (a * b) = ν a * D b + D a * ν b) ∧
      (∀ v ∈ K, 0 ≤ D v.val) ∧ (∀ w : twin p q, ℓ w ≤ 0 → D w.val ≤ 0)) := by
  let ρ := twinCharacter p q e ℓ he h
  have b (v : twin p q) : ρ v.val = ρ e.val * ℓ v :=
    twinCharacter_mem p q e ℓ he h v
  rcases lt_trichotomy 0 (ρ e.val) with pos | z | neg
  · refine Or.inl ⟨ρ, hp, pos, fun v hv => ?_, fun w hw => ?_⟩
    · rw [b v]
      exact mul_nonneg pos.le (hk v hv)
    · rw [b w]
      exact mul_nonpos_of_nonneg_of_nonpos pos.le hw
  · obtain ⟨ht, D, ext, rule⟩ := twin_tangent p q ρ ℓ h (fun v => by
      rw [b v, ← z, zero_mul])
    refine Or.inr (Or.inr ⟨ρ, D, ht, (ext e).trans he, rule, ?_, ?_⟩)
    · exact fun v hv => (hk v hv).trans_eq (ext v).symm
    · exact fun w hw => (ext w).trans_le hw
  · refine Or.inr (Or.inl ⟨ρ, hp, neg, fun v hv => ?_, fun w hw => ?_⟩)
    · rw [b v]
      exact mul_nonpos_of_nonpos_of_nonneg neg.le (hk v hv)
    · rw [b w]
      exact mul_nonneg_of_nonpos_of_nonpos neg.le hw

theorem twin_signals_of_char (e : twin p q) (ℓ : twin p q →ₗ[ℝ] ℝ) (he : ℓ e = 1)
    (h : ∀ (a : A) (v : twin p q), ℓ (twinAct p q a v) = ℓ (twinAct p q a e) * ℓ v)
    {S : Set A} {K : Set (twin p q)}
    (hp : ∀ a ∈ S, 0 ≤ ℓ (twinAct p q a e)) (hk : ∀ v ∈ K, 0 ≤ ℓ v)
    {w : twin p q} (hw : ℓ w ≤ 0) : TwinSignals p q S K e w := by
  rcases twin_character_cases p q e ℓ he h hp hk with
    ⟨ρ, pos, z, g, c⟩ | ⟨ρ, pos, z, g, c⟩ | ⟨ν, D, ht, z, rule, g, c⟩
  · exact Or.inl ⟨ρ, pos, z, g, c w hw⟩
  · exact Or.inr (Or.inl ⟨ρ, pos, z, g, c w hw⟩)
  · exact Or.inr (Or.inr ⟨ν, D, ht, z, rule, g, c w hw⟩)

end AnchorRates

#print axioms AnchorRates.TwinSignals
#print axioms AnchorRates.twin_character_cases
#print axioms AnchorRates.twin_signals_of_char
