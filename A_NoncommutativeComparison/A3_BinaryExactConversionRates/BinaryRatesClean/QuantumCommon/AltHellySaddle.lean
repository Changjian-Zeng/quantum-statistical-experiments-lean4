import QuantumCommon.AltHellyDomain
import QuantumCommon.AltHellyClosed

noncomputable section
namespace QuantumCommon
open Set QCert

variable {J : Type} [TopologicalSpace J] [CompactSpace J] [Nonempty J]

/-- An optimal lower threshold and an optimal finitely supported probability
    distribution exist at the same value. Only separate continuity is required. -/
theorem affine_image_saddle {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {K : Set E} {f : J → E → ℝ} (g : E →ₗ[ℝ] F) (hg : Set.InjOn g K)
    (hc : IsCompact K) (hn : K.Nonempty) (hv : Convex ℝ K)
    (hf : ∀ j, Continuous (f j)) (hj : ∀ x, Continuous fun j => f j x)
    (ha : ∀ j x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f j (a • x + b • y) = a * f j x + b * f j y) :
    ∃ r : ℝ, ∃ x ∈ K, (∀ j, r ≤ f j x) ∧
      ∃ (q : Fin (Module.finrank ℝ F + 1) → J) (w : Fin (Module.finrank ℝ F + 1) → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ y ∈ K, (∑ i, w i * f (q i) y) ≤ r := by
  let A := {r : ℝ | ∃ x ∈ K, ∀ j, r ≤ f j x}
  have hne : A.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨t,ht⟩ := isCompact_univ.bddBelow_image (hj x).continuousOn
    exact ⟨t,x,hx,fun j => ht (mem_image_of_mem _ (mem_univ j))⟩
  have hb : BddAbove A := by
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨t,ht⟩ := hc.bddAbove_image (hf j).continuousOn
    refine ⟨t,?_⟩
    rintro r ⟨x,hx,h⟩
    exact (h j).trans (ht (mem_image_of_mem _ hx))
  obtain ⟨x,hx,h⟩ := (lower_thresholds_closed hc hf).csSup_mem hne hb
  refine ⟨sSup A,x,hx,h,?_⟩
  let n := Module.finrank ℝ F + 1
  let B := {r : ℝ | ∃ (q : Fin n → J) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = 1 ∧ ∀ y ∈ K, (∑ i, w i * f (q i) y) ≤ r}
  have hi : Ioi (sSup A) ⊆ B := by
    intro r hr
    have hfail : ¬ ∃ y ∈ K, ∀ j, 0 ≤ f j y - r := by
      rintro ⟨y,hy,hy'⟩
      exact (not_le.mpr (mem_Ioi.mp hr))
        (le_csSup hb (show r ∈ A from ⟨y,hy,fun j => sub_nonneg.mp (hy' j)⟩))
    obtain ⟨T,ht,w,hw,ε,hε,hw'⟩ := affine_image_separation (f := fun j y => f j y - r)
      g hg hc hv (fun j => (hf j).sub continuous_const) (by
        intro j y z a b ha' hb' hab
        rw [ha j y z a b ha' hb' hab]
        linarith only [congrArg (fun t => t * r) hab]) hfail
    obtain ⟨q,v,hv₀,hv₁,hv'⟩ := distribution_of_strict_bound
      (f := f) (r := r) hn ht hw hε hw'
    exact ⟨q,v,hv₀,hv₁,fun y hy => (hv' y hy).le⟩
  have hcl : closure (Ioi (sSup A)) ⊆ B :=
    closure_minimal hi (upper_thresholds_closed n K hj)
  rw [closure_Ioi] at hcl
  exact hcl self_mem_Ici

/-- At the exact optimum the same reduced coordinate count bounds support,
    including when the optimal threshold is zero. -/
theorem altDomain_saddle {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
    {X : Fin 2 → Sq I} {Y : Fin 2 → Sq G} (u : WinFace X) (v : WinFace Y)
    {f : J → Sq (u.W × v.W) → ℝ} (hn : (altDomain u v).Nonempty)
    (hf : ∀ j, Continuous (f j)) (hj : ∀ x, Continuous fun j => f j x)
    (ha : ∀ j x y (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      f j (a • x + b • y) = a * f j x + b * f j y) :
    ∃ r : ℝ, ∃ x ∈ altDomain u v, (∀ j, r ≤ f j x) ∧
      ∃ (q : Fin (altDim u.W v.W) → J) (w : Fin (altDim u.W v.W) → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ y ∈ altDomain u v, (∑ i, w i * f (q i) y) ≤ r := by
  obtain ⟨i⟩ := u.nw
  obtain ⟨j⟩ := v.nw
  have h := affine_image_saddle (reducedChoi i j) (altDomain_reduced_injective u v i j)
    (altDomain_compact u v) hn (altDomain_convex u v) hf hj ha
  rw [Module.finrank_pi, Fintype.card_prod, reducedPairs_card, reducedPairs_card] at h
  exact h

end QuantumCommon
