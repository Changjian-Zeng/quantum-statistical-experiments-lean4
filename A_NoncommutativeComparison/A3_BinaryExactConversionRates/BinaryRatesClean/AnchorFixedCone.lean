import AnchorFixedBase

noncomputable section

open Set

namespace AnchorRates

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}

def baseHull (K : Set E) : Set E :=
  {v | ∃ a : ℝ, 0 ≤ a ∧ ∃ x ∈ K, v = a • x}

theorem baseHull_smul {x : E} (h : x ∈ baseHull K) {b : ℝ} (hb : 0 ≤ b) :
    b • x ∈ baseHull K := by
  obtain ⟨a, ha, y, hy, rfl⟩ := h
  exact ⟨b * a, mul_nonneg hb ha, y, hy, smul_smul _ _ _⟩

theorem baseHull_add (vk : Convex ℝ K) {x y : E}
    (hx : x ∈ baseHull K) (hy : y ∈ baseHull K) : x + y ∈ baseHull K := by
  obtain ⟨a, ha, v, hv, rfl⟩ := hx
  obtain ⟨b, hb, w, hw, rfl⟩ := hy
  have hab := add_nonneg ha hb
  obtain eq | pos := hab.eq_or_lt
  · have ea : a = 0 := by linarith
    have eb : b = 0 := by linarith
    exact ⟨0, le_rfl, v, hv, by simp [ea, eb]⟩
  refine ⟨a + b, hab, _, vk hv hw (div_nonneg ha hab) (div_nonneg hb hab)
    (by rw [← add_div, div_self pos.ne']), ?_⟩
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']

theorem baseHull_normal {u : E →ₗ[ℝ] ℝ} (onK : ∀ x ∈ K, u x = 1)
    {v : E} (h : v ∈ baseHull K) : 0 ≤ u v ∧ ∃ x ∈ K, v = u v • x := by
  obtain ⟨a, ha, x, hx, rfl⟩ := h
  rw [map_smul, onK _ hx, smul_eq_mul, mul_one]
  exact ⟨ha, x, hx, rfl⟩

theorem baseHull_stable {A : E →ₗ[ℝ] E} {u : E →ₗ[ℝ] ℝ}
    (stay : ∀ x ∈ K, (u (A x))⁻¹ • A x ∈ K) (pos : ∀ x ∈ K, 0 < u (A x))
    {v : E} (h : v ∈ baseHull K) : A v ∈ baseHull K := by
  obtain ⟨a, ha, x, hx, rfl⟩ := h
  rw [map_smul]
  apply baseHull_smul _ ha
  exact ⟨u (A x), (pos _ hx).le, _, stay _ hx, (smul_inv_smul₀ (pos _ hx).ne' _).symm⟩

variable [TopologicalSpace E] [T2Space E] [ContinuousSMul ℝ E]

theorem baseHull_closed (ck : IsCompact K) {u : E →ₗ[ℝ] ℝ} (cu : Continuous u)
    (onK : ∀ x ∈ K, u x = 1) : IsClosed (baseHull K) := by
  have he : baseHull K = {v | 0 ≤ u v} ∩ {v | ∃ x ∈ K, v = u v • x} := by
    ext v
    exact ⟨baseHull_normal onK, fun h => ⟨u v, h.1, h.2⟩⟩
  rw [he]
  apply (isClosed_le continuous_const cu).inter
  apply anchor_projection ck
  exact isClosed_eq (by fun_prop) (by fun_prop)

end AnchorRates

#print axioms AnchorRates.baseHull
#print axioms AnchorRates.baseHull_smul
#print axioms AnchorRates.baseHull_add
#print axioms AnchorRates.baseHull_normal
#print axioms AnchorRates.baseHull_stable
#print axioms AnchorRates.baseHull_closed

