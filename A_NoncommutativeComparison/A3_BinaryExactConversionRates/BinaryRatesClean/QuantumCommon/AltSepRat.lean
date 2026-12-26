import QuantumCommon.AltSepNorm

noncomputable section
open Set
namespace QuantumCommon

variable {E J : Type} [Fintype J] [TopologicalSpace E]
  {K : Set E} {f : E → ℝ} {g : J → E → ℝ}

/-- Strict separation on a compact set survives a simultaneous rational
    perturbation of every coefficient and of the margin. -/
theorem rationalize_strict_sum (hc : IsCompact K) (hf : Continuous f)
    (hg : ∀ j, Continuous (g j)) {w : J → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ K, f x + ∑ j, w j * g j x ≤ -ε) :
    ∃ v : J → ℚ, ∃ η : ℚ, 0 < η ∧
      ∀ x ∈ K, f x + ∑ j, (v j : ℝ) * g j x ≤ -(η : ℝ) := by
  obtain ⟨η, hη, hηε⟩ := exists_rat_btwn hε
  let F (p : (J → ℝ) × E) := f p.2 + ∑ j, p.1 j * g j p.2
  have hF : Continuous F := by
    refine (hf.comp continuous_snd).add (continuous_finsetSum _ fun j _ => ?_)
    exact ((continuous_apply j).comp continuous_fst).mul ((hg j).comp continuous_snd)
  have hsub : ({w} : Set (J → ℝ)) ×ˢ K ⊆ F ⁻¹' Iio (-(η : ℝ)) := by
    rintro ⟨v, x⟩ ⟨(rfl : v = w), hx⟩
    exact (h x hx).trans_lt (neg_lt_neg hηε)
  obtain ⟨U, V, hU, _, hw, hK, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hc (isOpen_Iio.preimage hF) hsub
  have hd : DenseRange (fun v : J → ℚ => fun j => (v j : ℝ)) :=
    DenseRange.piMap (f := fun _ : J => fun z : ℚ => (z : ℝ)) fun _ => Rat.denseRange_cast
  obtain ⟨v, hv⟩ := hd.exists_mem_open hU ⟨w, singleton_subset_iff.mp hw⟩
  refine ⟨v, η, by exact_mod_cast hη, fun x hx => ?_⟩
  exact le_of_lt (huv (mk_mem_prod hv (hK hx)))

variable [AddCommGroup E] [Module ℝ E]

/-- A rational signed table suffices on the whole compact convex domain. -/
theorem finite_affine_equality_rat
    (hc : IsCompact K) (hv : Convex ℝ K) (hf : Continuous f)
    (ha : ∀ x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) = a * f x + b * f y)
    (hg : ∀ j, Continuous (g j))
    (hb : ∀ j x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      g j (a • x + b • y) = a * g j x + b * g j y)
    (hn : ¬ ∃ x ∈ K, 0 ≤ f x ∧ ∀ j, g j x = 0) :
    ∃ w : J → ℚ, ∃ ε : ℚ, 0 < ε ∧
      ∀ x ∈ K, f x + ∑ j, (w j : ℝ) * g j x ≤ -(ε : ℝ) := by
  obtain ⟨w, ε, hε, h⟩ := finite_affine_equality_normal hc hv hf ha hg hb hn
  exact rationalize_strict_sum hc hf hg hε h

end QuantumCommon
