import Mathlib.Analysis.Convex.Radon
import QuantumCommon.AltSep

noncomputable section
namespace QuantumCommon

variable {E I : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {K : Set E} {f : I → E → ℝ}

/-- Helly's bound in any affine coordinates that distinguish points of the domain. -/
theorem affine_image_separation {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (g : E →ₗ[ℝ] F) (hg : Set.InjOn g K)
    (hc : IsCompact K) (hv : Convex ℝ K) (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f i (a • x + b • y) = a * f i x + b * f i y)
    (hn : ¬ ∃ x ∈ K, ∀ i, 0 ≤ f i x) :
    ∃ S : Finset I, S.card ≤ Module.finrank ℝ F + 1 ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ K, (∑ i ∈ S, w i * f i x) ≤ -ε := by
  obtain ⟨T, hT⟩ := compact_finite_failure hc hf hn
  suffices ∃ S : Finset I, S.card ≤ Module.finrank ℝ F + 1 ∧
      ¬ ∃ x ∈ K, ∀ i ∈ S, 0 ≤ f i x by
    obtain ⟨S, hS, hs⟩ := this
    exact ⟨S, hS, finset_affine_separation S hc hv hf ha hs⟩
  by_cases h : T.card ≤ Module.finrank ℝ F + 1
  · exact ⟨T, h, hT⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  let C (i : I) := g '' {x | x ∈ K ∧ 0 ≤ f i x}
  have hC : ∀ i ∈ T, Convex ℝ (C i) := by
    intro i _
    apply Convex.linear_image
    intro x hx y hy a b ha' hb' hab
    refine ⟨hv hx.1 hy.1 ha' hb' hab, ?_⟩
    rw [ha i x y a b ha' hb' hab]
    exact add_nonneg (mul_nonneg ha' hx.2) (mul_nonneg hb' hy.2)
  by_contra hfail
  have hsmall : ∀ S ⊆ T, S.card ≤ Module.finrank ℝ F + 1 → (⋂ i ∈ S, C i).Nonempty := by
    intro S _ hS
    obtain ⟨x, hx, hx'⟩ := Classical.byContradiction fun hs => hfail ⟨S, hS, hs⟩
    exact ⟨_, Set.mem_iInter₂.mpr fun i hi => ⟨x, ⟨hx, hx' i hi⟩, rfl⟩⟩
  obtain ⟨z, hz⟩ := Convex.helly_theorem' hC hsmall
  obtain ⟨x, hx, hx'⟩ := Set.mem_iInter₂.mp hz j hj
  apply hT
  refine ⟨x, hx.1, fun i hi => ?_⟩
  obtain ⟨y, hy, hy'⟩ := Set.mem_iInter₂.mp hz i hi
  exact (hg hy.1 hx.1 (hy'.trans hx'.symm)) ▸ hy.2

/-- A uniform negative certificate on at most one more than the ambient dimension. -/
theorem bounded_affine_separation [FiniteDimensional ℝ E]
    (hc : IsCompact K) (hv : Convex ℝ K) (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f i (a • x + b • y) = a * f i x + b * f i y)
    (hn : ¬ ∃ x ∈ K, ∀ i, 0 ≤ f i x) :
    ∃ S : Finset I, S.card ≤ Module.finrank ℝ E + 1 ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ K, (∑ i ∈ S, w i * f i x) ≤ -ε :=
  affine_image_separation LinearMap.id (fun _ _ _ _ h => h) hc hv hf ha hn

end QuantumCommon
