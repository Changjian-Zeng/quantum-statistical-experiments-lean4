import QuantumCommon.LoopData

/-! Resolve a vector into its two sign components without normalizing
either one. A component is allowed to vanish. -/
namespace QuantumCommon
open Matrix
variable {ι τ : Type} [Fintype τ] [DecidableEq τ]
    {F Z : Matrix τ τ ℂ}

theorem power_upper_split (W : Submodule ℂ (ι → ℂ)) (V : Matrix ι τ ℂ)
    (hz : Z * Z = 1) (x : τ → ℂ)
    (h : ∀ (y : τ → ℂ) (c : ℂ), Z *ᵥ y = c • y →
      (y = x + Z *ᵥ x ∨ y = x - Z *ᵥ x) → V *ᵥ y ∈ W) : V *ᵥ x ∈ W := by
  have hp : Z *ᵥ (x + Z *ᵥ x) = (1:ℂ) • (x + Z *ᵥ x) := by
    rw [mulVec_add,mulVec_mulVec,hz,one_mulVec,one_smul,add_comm]
  have hm : Z *ᵥ (x - Z *ᵥ x) = (-1:ℂ) • (x - Z *ᵥ x) := by
    rw [mulVec_sub,mulVec_mulVec,hz,one_mulVec,neg_one_smul,neg_sub]
  have hh := W.add_mem (h _ _ hp (Or.inl rfl)) (h _ _ hm (Or.inr rfl))
  rw [← mulVec_add,show x + Z *ᵥ x + (x - Z *ᵥ x) = x + x by abel,
    mulVec_add,← two_smul ℂ] at hh
  exact (W.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp hh

omit [DecidableEq τ] in
theorem power_upper_transport (hc : F * Z = Z * F) {x : τ → ℂ} {c : ℂ}
    (hx : Z *ᵥ x = c • x) {y : τ → ℂ} (hy : y = x + F *ᵥ x ∨ y = x - F *ᵥ x) :
    Z *ᵥ y = c • y := by
  have hf : Z *ᵥ (F *ᵥ x) = c • (F *ᵥ x) := by
    rw [mulVec_mulVec,← hc,← mulVec_mulVec,hx,mulVec_smul]
  rcases hy with rfl | rfl
  · rw [mulVec_add,hx,hf,smul_add]
  · rw [mulVec_sub,hx,hf,smul_sub]

end QuantumCommon
