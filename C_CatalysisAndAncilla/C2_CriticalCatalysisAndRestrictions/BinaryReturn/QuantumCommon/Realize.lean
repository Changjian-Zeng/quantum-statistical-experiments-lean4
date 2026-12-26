import QuantumCommon.CatBlocks
import QuantumCat.SubmonoidRealization

/-! Realization of a full positive-input block table. The two experiments are
fixed across all lengths. The dimension-minimizing catalyst may depend on n. -/

namespace QuantumCommon
open QuantumCat

structure Realizes (S : AddSubmonoid ℕ) {d : ℕ} (X Y : Experiment 2 d) : Prop where
  hd : 4 ≤ d
  rational : ∀ (l : Fin 2) (i j : Fin d),
    (∃ q : ℚ, X l i j = (q : ℂ)) ∧ (∃ q : ℚ, Y l i j = (q : ℂ))
  hx : IsFaithfulExperiment X
  hy : IsFaithfulExperiment Y
  ix : IsIrreducibleExperiment X
  iy : IsIrreducibleExperiment Y
  plain (n m : ℕ) (hn : 0 < n) :
    plainBlocks X Y n m ↔ m < n ∨ (m = n ∧ n ∈ S)
  witness (n : ℕ) (hn : 0 < n) :
    ∃ K : Experiment 2 (minCatDim S n), FaithfulAux K ∧
      K 0 * K 1 = K 1 * K 0 ∧ fixedBlocks X Y K n n
  lower (n : ℕ) (hn : 0 < n) {c : ℕ} (K : Experiment 2 c)
      (hk : PairwiseAux K) (hf : fixedBlocks X Y K n n) :
    minCatDim S n ≤ c

private theorem realize_of_native {S : AddSubmonoid ℕ} (hs : ∃ a ∈ S, 0 < a)
    {d : ℕ} {X Y : Experiment 2 d} (hd : 4 ≤ d)
    (hr : ∀ (l : Fin 2) (i j : Fin d),
      (∃ q : ℚ, X l i j = (q : ℂ)) ∧ (∃ q : ℚ, Y l i j = (q : ℂ)))
    (hx : IsFaithfulExperiment X) (hy : IsFaithfulExperiment Y)
    (ix : IsIrreducibleExperiment X) (iy : IsIrreducibleExperiment Y)
    (h : ∀ n : ℕ, 0 < n →
      (ExactConvertible (expTensorPow X n) (expTensorPow Y n) ↔ n ∈ S) ∧
      ExactConvertible (expTensorPow X n) (expTensorPow Y (n - 1)) ∧
      (∀ m : ℕ, n < m → ¬ ExactConvertible (expTensorPow X n) (expTensorPow Y m)) ∧
      (∃ K : Experiment 2 (minCatDim S n), IsFaithfulExperiment K ∧
        K 0 * K 1 = K 1 * K 0 ∧
        CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K) ∧
      (∀ c (K : Experiment 2 c), IsPairwiseNonOrthogonal K →
        CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K →
        minCatDim S n ≤ c)) : Realizes S X Y := by
  refine ⟨hd, hr, hx, hy, ix, iy, ?_, ?_, ?_⟩
  · intro n m hn
    obtain ⟨he, hp, hu, _⟩ := h n hn
    constructor
    · intro hf
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact .inl hlt
      · exact .inr ⟨rfl, he.mp ((cat_plain_iff X Y _ _).mpr hf)⟩
      · exact (hu m hgt ((cat_plain_iff X Y n m).mpr hf)).elim
    · rintro (hlt | ⟨rfl, hm⟩)
      · have stable := plain_stable X Y (fun i => (hx i).2) (fun i => (hy i).2)
        exact stable.down ((cat_plain_iff X Y n (n - 1)).mp hp) (by omega)
      · exact (cat_plain_iff X Y _ _).mp (he.mpr hm)
  · intro n hn
    obtain ⟨K, hK, hc, hf⟩ := (h n hn).2.2.2.1
    exact ⟨K, ⟨minCatDim_pos hs n, (cat_faithful_iff K).mp hK⟩, hc,
      (cat_fixed_iff X Y K n n).mp hf⟩
  · intro n hn c K hk hf
    exact (h n hn).2.2.2.2 c K ((cat_pairwise_iff K).mpr hk)
      ((cat_fixed_iff X Y K n n).mpr hf)

theorem realize_lengths (S : AddSubmonoid ℕ) (hs : ∃ a ∈ S, 0 < a) :
    ∃ d, ∃ X Y : Experiment 2 d, Realizes S X Y := by
  obtain ⟨d, X, Y, hd, hr, hx, hy, ix, iy, h⟩ := binaryCat_submonoid_realization_master S hs
  exact ⟨d, X, Y, realize_of_native hs hd hr hx hy ix iy h⟩

/-- Retain the actual generator-dependent dimension when a generating set is specified. -/
theorem realize_generated {G : Finset ℕ} (hne : G.Nonempty) (hpos : ∀ g ∈ G, 0 < g) :
    Realizes (AddSubmonoid.closure (G : Set ℕ))
      (submonoidSourceExp hne) (submonoidTargetExp hne) := by
  have hg := Finset.min'_mem G hne
  let g := G.min' hne
  exact realize_of_native ⟨g, AddSubmonoid.subset_closure hg, hpos g hg⟩
    (submonoidDim_ge_four hne hpos) (submonoid_experiments_entries_rational hne)
    (isFaithful_submonoidSourceExp hne) (isFaithful_submonoidTargetExp hne hpos)
    (isIrreducible_submonoidExperiments hne hpos).1
    (isIrreducible_submonoidExperiments hne hpos).2
    (fun n hn => ⟨exactConvertible_submonoid_iff_mem hne hpos n,
      exactConvertible_submonoid_pred hne hpos hn,
      fun _ hnm => not_exactConvertible_submonoid_gt hne hpos hnm,
      exists_commuting_catalyst_all_n hne hpos hn,
      fun _ K hk hf => minCatDim_le_of_nonorthogonal_catalyst hne hpos hn K hk hf⟩)

end QuantumCommon
