import QuantumCommon.AltSepEq

noncomputable section
open Set
namespace QuantumCommon

variable {E J : Type} [TopologicalSpace E] {K : Set E} {f : E → ℝ} {g : J → E → ℝ}

/-- A small increase in the coefficient of the distinguished function
    permits division by a strictly positive number, even on an empty set. -/
theorem normalize_affine_multiplier (hc : IsCompact K) (hf : Continuous f)
    {a ε : ℝ} {s : Finset J} {w : J → ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (h : ∀ x ∈ K, a * f x + ∑ j ∈ s, w j * g j x ≤ -ε) :
    ∃ (v : J → ℝ) (η : ℝ), 0 < η ∧ ∀ x ∈ K, f x + ∑ j ∈ s, v j * g j x ≤ -η := by
  obtain ⟨B, hB⟩ := hc.bddAbove_image hf.continuousOn
  let δ := (ε / 2) / (|B| + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 0 < a + δ := add_pos_of_nonneg_of_pos ha hδ
  refine ⟨fun j => (a + δ)⁻¹ * w j, (a + δ)⁻¹ * (ε / 2), by positivity, ?_⟩
  intro x hx
  have hbound : f x ≤ |B| + 1 :=
    (hB (mem_image_of_mem _ hx)).trans ((le_abs_self B).trans (lt_add_one _).le)
  have hsmall : δ * f x ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hbound hδ.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  have hsum : (a + δ) * f x + ∑ j ∈ s, w j * g j x ≤ -(ε / 2) := by
    linarith only [h x hx, hsmall]
  have h' := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr ht).le
  rw [mul_add, inv_mul_cancel_left₀ ht.ne', Finset.mul_sum, mul_neg] at h'
  simpa only [mul_assoc] using h'

variable [AddCommGroup E] [Module ℝ E]

/-- The distinguished inequality can always be kept with coefficient one.
    No feasible point of the equality subsystem is required. -/
theorem compact_affine_normalized_separation
    (hc : IsCompact K) (hv : Convex ℝ K) (hf : Continuous f)
    (ha : ∀ x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y)
    (hg : ∀ j, Continuous (g j))
    (hb : ∀ j x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      g j (a • x + b • y) = a * g j x + b * g j y)
    (hn : ¬ ∃ x ∈ K, 0 ≤ f x ∧ ∀ j, g j x = 0) :
    ∃ (s : Finset J) (w : J → ℝ), ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K, f x + ∑ j ∈ s, w j * g j x ≤ -ε := by
  obtain ⟨a, s, w, h₀, ε, hε, h⟩ := compact_affine_equality_separation hc hv hf ha hg hb hn
  exact ⟨s, normalize_affine_multiplier hc hf h₀ hε h⟩

/-- The normalized certificate over the entire finite index type. -/
theorem finite_affine_equality_normal [Fintype J]
    (hc : IsCompact K) (hv : Convex ℝ K) (hf : Continuous f)
    (ha : ∀ x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y)
    (hg : ∀ j, Continuous (g j))
    (hb : ∀ j x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      g j (a • x + b • y) = a * g j x + b * g j y)
    (hn : ¬ ∃ x ∈ K, 0 ≤ f x ∧ ∀ j, g j x = 0) :
    ∃ w : J → ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, f x + ∑ j, w j * g j x ≤ -ε := by
  obtain ⟨a, w, h₀, ε, hε, h⟩ := finite_affine_equality_separation hc hv hf ha hg hb hn
  exact normalize_affine_multiplier hc hf h₀ hε h

end QuantumCommon

