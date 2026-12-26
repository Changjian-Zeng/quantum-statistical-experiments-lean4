module

public import MultiHypCatalysis.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Multi-Catalyst Synergy Activation Phase Hierarchy (`h = 2 → 3 → 4 → 5+`)

This module formalizes Pillar I of the multi-hypothesis quantum catalysis theory:
1. **Product Catalytic Non-Zero Spanning Word Algebra**:
   Matrix word products `matWordProd`, tensor-product multiplicativity, indexed subset tensor
   products `subsetTensorExp`, `HasCommonSpanningWord`, empty-set membership, downward closure,
   ineffectiveness of repeating identical catalysts, and maximal / minimal-all-way synergy bounds.
2. **`h = 2` Exact Upper Bound (`1`)**:
   Every family of pairwise non-orthogonal 2-hypothesis catalysts shares the universal spanning
   word `[0, 1]` across all subsets, yielding a unique maximal spanning subset (`Finset.univ`).
3. **Spectral Projection Engine & Alternating Projection Prolongation**:
   Positive eigenspace spectral projections of PSD operators, dominant-base exponential sum
   non-vanishing, simultaneous multiplicity inflation, and the alternating orthogonal projection
   prolongation theorem (`U (P Q)^{n+1} V = U (P Q P)^n P Q V ≠ 0` for all `n ≥ N₀`).
4. **`h = 3` and `h = 4` Exact Upper Bounds (`3` and `24`)**:
   Shortest spanning contiguous subword extraction, run-length compression, 3-record classification
   for `h = 3` (`card ≤ 3`, minimal all-way synergy order `r ≤ 3`), and 24-record classification
   for `h = 4` (`card ≤ 24`, minimal all-way synergy order `r ≤ 24`).
5. **`h ≥ 5` Complete Downward-Closed Quantum Realization (`∞`)**:
   Explicit tridiagonal path Gram matrices `G = I + (1/4) A_path`, five-color directed winding
   potential `Δ` proving invariant winding `3b + 1` on `w_b = 0 (1 2 3)^b 4`, missing-one classical
   marker blocks, and realization of every downward-closed subset family containing `∅`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MultiHypCatalysis

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Matrix Word Products, Subset Tensor Products, and Downward Closure -/

/-- Ordered matrix product `M_{w_1} ⋯ M_{w_s}` along a finite hypothesis label word `w`. -/
def matWordProd {h d : ℕ} (M : Experiment h d) (w : List (Fin h)) :
    Matrix (Fin d) (Fin d) ℂ :=
  (w.map M).prod

@[simp]
lemma matWordProd_nil {h d : ℕ} (M : Experiment h d) :
    matWordProd M [] = 1 := rfl

@[simp]
lemma matWordProd_cons {h d : ℕ} (M : Experiment h d) (i : Fin h) (w : List (Fin h)) :
    matWordProd M (i :: w) = M i * matWordProd M w := by
  simp [matWordProd]

@[simp]
lemma matWordProd_singleton {h d : ℕ} (M : Experiment h d) (i : Fin h) :
    matWordProd M [i] = M i := by
  simp [matWordProd]

lemma matWordProd_append {h d : ℕ} (M : Experiment h d) (w₁ w₂ : List (Fin h)) :
    matWordProd M (w₁ ++ w₂) = matWordProd M w₁ * matWordProd M w₂ := by
  simp [matWordProd, List.map_append, List.prod_append]

lemma matWordProd_replicate {h d : ℕ} (M : Experiment h d) (n : ℕ) (i : Fin h) :
    matWordProd M (List.replicate n i) = (M i) ^ n := by
  simp [matWordProd, List.map_replicate, List.prod_replicate]

/-- If all operators `M i` are Hermitian, `(matWordProd M w)ᴴ = matWordProd M w.reverse`. -/
lemma matWordProd_conjTranspose_of_isHermitian {h d : ℕ} {M : Experiment h d}
    (hHerm : ∀ i : Fin h, (M i).IsHermitian) (w : List (Fin h)) :
    (matWordProd M w)ᴴ = matWordProd M w.reverse := by
  induction w with
  | nil => simp [matWordProd]
  | cons i w ih =>
    rw [List.reverse_cons, matWordProd_append, matWordProd_cons, conjTranspose_mul,
      ih, (hHerm i).eq, matWordProd_singleton]

lemma matWordProd_reverse_ne_zero_iff {h d : ℕ} {M : Experiment h d}
    (hHerm : ∀ i : Fin h, (M i).IsHermitian) (w : List (Fin h)) :
    matWordProd M w.reverse ≠ 0 ↔ matWordProd M w ≠ 0 := by
  rw [← matWordProd_conjTranspose_of_isHermitian hHerm]
  constructor
  · intro h h0; apply h; simp [h0]
  · intro h h0; apply h
    have h1 := congrArg conjTranspose h0
    simpa using h1

/-- Non-vanishing of `matWordProd` passes to every contiguous subword (infix). -/
lemma matWordProd_ne_zero_of_infix {h d : ℕ} {M : Experiment h d}
    {v w : List (Fin h)} (hinf : v <:+: w) (hne : matWordProd M w ≠ 0) :
    matWordProd M v ≠ 0 := by
  rcases hinf with ⟨s, t, rfl⟩
  intro hv
  apply hne
  rw [matWordProd_append, matWordProd_append, hv, Matrix.mul_zero, Matrix.zero_mul]

/-- Tensor multiplicativity of `matWordProd` on `A ⊗ₑ B`. -/
lemma matWordProd_expTensor {h d₁ d₂ : ℕ} (A : Experiment h d₁) (B : Experiment h d₂)
    (w : List (Fin h)) :
    matWordProd (A ⊗ₑ B) w = matWordProd A w ⊗ₘ matWordProd B w := by
  induction w with
  | nil =>
    simp [matWordProd, matTensor_one]
  | cons i w ih =>
    rw [matWordProd_cons, matWordProd_cons, matWordProd_cons, ih, ← matTensor_mul]
    rfl

/-- Kronecker tensor product of two complex matrices is non-zero iff both factors are non-zero. -/
lemma matTensor_ne_zero_iff {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ B ≠ 0 ↔ A ≠ 0 ∧ B ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hA; apply h; subst hA; ext p q; simp [matTensor_apply]
    · intro hB; apply h; subst hB; ext p q; simp [matTensor_apply]
  · rintro ⟨hA, hB⟩ h0
    have ⟨i₁, hi₁⟩ : ∃ i₁, ∃ j₁, A i₁ j₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hA (Matrix.ext hall)
    rcases hi₁ with ⟨j₁, hij₁⟩
    have ⟨i₂, hi₂⟩ : ∃ i₂, ∃ j₂, B i₂ j₂ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hB (Matrix.ext hall)
    rcases hi₂ with ⟨j₂, hij₂⟩
    have hentry := congrFun (congrFun h0 (finProdFinEquiv (i₁, i₂))) (finProdFinEquiv (j₁, j₂))
    simp only [matTensor_apply, Equiv.symm_apply_apply, Matrix.zero_apply] at hentry
    exact mul_ne_zero hij₁ hij₂ hentry

lemma one_matrix_ne_zero {d : ℕ} (hd : 0 < d) :
    (1 : Matrix (Fin d) (Fin d) ℂ) ≠ 0 := by
  intro h
  let i₀ : Fin d := ⟨0, hd⟩
  have h0 := congrFun (congrFun h i₀) i₀
  simp at h0

/-- Trivial 1-dimensional constant quantum experiment `I_1`. -/
def trivialOneDimExp (h : ℕ) : Experiment h 1 :=
  fun _ => 1

lemma matWordProd_trivialOneDimExp (h : ℕ) (w : List (Fin h)) :
    matWordProd (trivialOneDimExp h) w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [matWordProd_cons, trivialOneDimExp, ih]

/-- Dimension of the ordered tensor product of catalysts over a list of indices `L`. -/
def listTensorDim {r : ℕ} (d : Fin r → ℕ) : List (Fin r) → ℕ
  | [] => 1
  | a :: L => d a * listTensorDim d L

/-- Ordered tensor product of catalysts over a list of indices `L`. -/
def listTensorExp {h r : ℕ} {d : Fin r → ℕ} (K : (a : Fin r) → Experiment h (d a)) :
    (L : List (Fin r)) → Experiment h (listTensorDim d L)
  | [] => trivialOneDimExp h
  | a :: L => K a ⊗ₑ listTensorExp K L

lemma matWordProd_listTensorExp_ne_zero_iff {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) (L : List (Fin r)) (w : List (Fin h)) :
    matWordProd (listTensorExp K L) w ≠ 0 ↔ ∀ a ∈ L, matWordProd (K a) w ≠ 0 := by
  induction L with
  | nil =>
    change matWordProd (trivialOneDimExp h) w ≠ 0 ↔ ∀ a ∈ ([] : List (Fin r)), matWordProd (K a) w ≠ 0
    rw [matWordProd_trivialOneDimExp]
    simp [one_matrix_ne_zero Nat.one_pos]
  | cons a L ih =>
    change matWordProd (K a ⊗ₑ listTensorExp K L) w ≠ 0 ↔
      ∀ b ∈ (a :: L), matWordProd (K b) w ≠ 0
    rw [matWordProd_expTensor, matTensor_ne_zero_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

/-- Canonical ordered list of elements of `D : Finset (Fin r)` in increasing order. -/
def finsetToOrderedList {r : ℕ} (D : Finset (Fin r)) : List (Fin r) :=
  (List.finRange r).filter (· ∈ D)

lemma mem_finsetToOrderedList_iff {r : ℕ} (D : Finset (Fin r)) (a : Fin r) :
    a ∈ finsetToOrderedList D ↔ a ∈ D := by
  simp [finsetToOrderedList, List.mem_finRange]

@[simp]
lemma finsetToOrderedList_empty (r : ℕ) :
    finsetToOrderedList (∅ : Finset (Fin r)) = [] := by
  simp [finsetToOrderedList]

/-- Hilbert-space dimension of the subset tensor-product catalyst `⨂_{a ∈ D} K^a` (1 for `∅`). -/
def subsetTensorDim {r : ℕ} (d : Fin r → ℕ) (D : Finset (Fin r)) : ℕ :=
  listTensorDim d (finsetToOrderedList D)

/-- Subset tensor-product catalyst `⨂_{a ∈ D} K^a`, defaulting to 1D `trivialOneDimExp` on `∅`. -/
def subsetTensorExp {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) (D : Finset (Fin r)) :
    Experiment h (subsetTensorDim d D) :=
  listTensorExp K (finsetToOrderedList D)

/-- Tensor-product word non-vanishing equivalence: the subset tensor product `⨂_{a ∈ D} K^a`
    has non-zero word product on `w` if and only if every individual factor `a ∈ D` does. -/
theorem matWordProd_subsetTensorExp_ne_zero_iff {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) (D : Finset (Fin r)) (w : List (Fin h)) :
    matWordProd (subsetTensorExp K D) w ≠ 0 ↔ ∀ a ∈ D, matWordProd (K a) w ≠ 0 := by
  change matWordProd (listTensorExp K (finsetToOrderedList D)) w ≠ 0 ↔
    ∀ a ∈ D, matWordProd (K a) w ≠ 0
  rw [matWordProd_listTensorExp_ne_zero_iff]
  simp [mem_finsetToOrderedList_iff]

/-- A finite word `w : List (Fin h)` is a spanning word if it visits all `h` hypotheses. -/
def IsSpanningWord {h : ℕ} (w : List (Fin h)) : Prop :=
  ∀ i : Fin h, i ∈ w

lemma isSpanningWord_finRange (h : ℕ) : IsSpanningWord (List.finRange h) :=
  fun i => List.mem_finRange i

lemma isSpanningWord_reverse_iff {h : ℕ} (w : List (Fin h)) :
    IsSpanningWord w.reverse ↔ IsSpanningWord w := by
  simp [IsSpanningWord]

/-- Single-experiment spanning word predicate: `M` admits a full-alphabet non-zero word product. -/
def HasSpanningWord {h d : ℕ} (M : Experiment h d) : Prop :=
  ∃ w : List (Fin h), IsSpanningWord w ∧ matWordProd M w ≠ 0

/-- Subset common spanning word predicate for an `r`-catalyst family `K^1, ..., K^r`:
    there exists a single spanning word `w` on `Fin h` whose matrix product is non-zero
    on `K a` for every `a ∈ D`. -/
def HasCommonSpanningWord {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) (D : Finset (Fin r)) : Prop :=
  ∃ w : List (Fin h), IsSpanningWord w ∧ ∀ a ∈ D, matWordProd (K a) w ≠ 0

/-- Exact equivalence between `HasCommonSpanningWord K D` and existence of a non-zero spanning
    word for the tensor-product catalyst `subsetTensorExp K D = ⨂_{a ∈ D} K^a`. -/
theorem hasSpanningWord_subsetTensorExp_iff {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) (D : Finset (Fin r)) :
    HasSpanningWord (subsetTensorExp K D) ↔ HasCommonSpanningWord K D := by
  unfold HasSpanningWord HasCommonSpanningWord
  refine exists_congr fun w => and_congr_right fun _ => ?_
  exact matWordProd_subsetTensorExp_ne_zero_iff K D w

/-- The empty catalyst combination `∅` always belongs to `{D | HasCommonSpanningWord K D}`. -/
theorem hasCommonSpanningWord_empty {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) :
    HasCommonSpanningWord K ∅ :=
  ⟨List.finRange h, isSpanningWord_finRange h, fun _ ha => False.elim (Finset.notMem_empty _ ha)⟩

/-- Downward closure of `{D | HasCommonSpanningWord K D}`. -/
theorem hasCommonSpanningWord_mono {h r : ℕ} {d : Fin r → ℕ}
    {K : (a : Fin r) → Experiment h (d a)} {D₁ D₂ : Finset (Fin r)}
    (hsub : D₁ ⊆ D₂) (h₂ : HasCommonSpanningWord K D₂) :
    HasCommonSpanningWord K D₁ := by
  rcases h₂ with ⟨w, hw, hall⟩
  exact ⟨w, hw, fun a ha => hall a (hsub ha)⟩

/-- Repeating the exact same catalyst `C` across `r` copies produces zero synergy:
    every nonempty subset `D` has a common spanning word iff a single copy `C` does,
    and if `C` has a spanning word then ALL subsets `D` (including `Finset.univ`) do. -/
theorem hasCommonSpanningWord_replicate_const {h r d_c : ℕ} (C : Experiment h d_c) :
    (∀ {D : Finset (Fin r)}, D.Nonempty →
      (HasCommonSpanningWord (fun _ : Fin r => C) D ↔ HasSpanningWord C)) ∧
    (HasSpanningWord C → ∀ D : Finset (Fin r), HasCommonSpanningWord (fun _ : Fin r => C) D) := by
  refine ⟨fun {D} hne => ?_, fun ⟨w, hw, hC⟩ D => ⟨w, hw, fun _ _ => hC⟩⟩
  rcases hne with ⟨a₀, ha₀⟩
  constructor
  · rintro ⟨w, hw, hall⟩
    exact ⟨w, hw, hall a₀ ha₀⟩
  · rintro ⟨w, hw, hC⟩
    exact ⟨w, hw, fun _ _ => hC⟩

/-- Taking any positive tensor power `C^{⊗ m}` (`m ≥ 1`) of a single catalyst `C` preserves
    the exact set of non-zero words and hence `HasSpanningWord`. -/
theorem matWordProd_expTensorPow_ne_zero_iff {h d : ℕ} (C : Experiment h d)
    {m : ℕ} (hm : 1 ≤ m) (w : List (Fin h)) :
    matWordProd (expTensorPow C m) w ≠ 0 ↔ matWordProd C w ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      change matWordProd (trivialOneDimExp h ⊗ₑ C) w ≠ 0 ↔ matWordProd C w ≠ 0
      rw [matWordProd_expTensor, matTensor_ne_zero_iff, matWordProd_trivialOneDimExp]
      simp [one_matrix_ne_zero Nat.one_pos]
    | succ m' =>
      change matWordProd (expTensorPow C (m' + 1) ⊗ₑ C) w ≠ 0 ↔ matWordProd C w ≠ 0
      rw [matWordProd_expTensor, matTensor_ne_zero_iff, ih (Nat.succ_le_succ (Nat.zero_le _)),
        and_self]

theorem hasSpanningWord_expTensorPow_iff {h d : ℕ} (C : Experiment h d)
    {m : ℕ} (hm : 1 ≤ m) :
    HasSpanningWord (expTensorPow C m) ↔ HasSpanningWord C := by
  unfold HasSpanningWord
  refine exists_congr fun w => and_congr_right fun _ => ?_
  exact matWordProd_expTensorPow_ne_zero_iff C hm w

/-- Maximal elements of the downward-closed spanning-word subset family. -/
def IsMaximalSpanningSubset {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) (D : Finset (Fin r)) : Prop :=
  HasCommonSpanningWord K D ∧
    ∀ D' : Finset (Fin r), HasCommonSpanningWord K D' → D ⊆ D' → D = D'

/-- Finite set of all maximal subsets supporting a common spanning word. -/
def maximalSpanningSubsets {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) : Finset (Finset (Fin r)) := by
  classical
  exact Finset.univ.filter (IsMaximalSpanningSubset K)

lemma mem_maximalSpanningSubsets_iff {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) (D : Finset (Fin r)) :
    D ∈ maximalSpanningSubsets K ↔ IsMaximalSpanningSubset K D := by
  classical
  simp [maximalSpanningSubsets]

/-- Minimal all-way (`r`-way) catalytic synergy: every proper subset `D ⊂ Fin r` admits a common
    spanning word (no universal rate gain), whereas the full ensemble `Finset.univ` does not. -/
def IsMinimalAllWaySynergy {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a)) : Prop :=
  (∀ D : Finset (Fin r), D ≠ Finset.univ → HasCommonSpanningWord K D) ∧
    ¬ HasCommonSpanningWord K Finset.univ

/-- Universal union-of-ideals bound: if `{D | HasCommonSpanningWord K D} = ⋃_{c : ι} 2^{F c}`,
    i.e., each `F c` has a common spanning word and every `D` with a common spanning word is
    contained in some `F c`, then every maximal spanning subset equals `F c` for some `c`, so
    `(maximalSpanningSubsets K).card ≤ Fintype.card ι`. -/
lemma card_maximalSpanningSubsets_le_of_cover {h r : ℕ} {d : Fin r → ℕ}
    {K : (a : Fin r) → Experiment h (d a)} {ι : Type*} [Fintype ι]
    (F : ι → Finset (Fin r))
    (hF_valid : ∀ c : ι, HasCommonSpanningWord K (F c))
    (hF_cover : ∀ D : Finset (Fin r), HasCommonSpanningWord K D → ∃ c : ι, D ⊆ F c) :
    (maximalSpanningSubsets K).card ≤ Fintype.card ι := by
  classical
  have hsub : maximalSpanningSubsets K ⊆ Finset.univ.image F := by
    intro D hD
    rw [mem_maximalSpanningSubsets_iff] at hD
    rcases hF_cover D hD.1 with ⟨c, hc⟩
    have heq : D = F c := hD.2 (F c) (hF_valid c) hc
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, heq.symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- If `K` exhibits minimal `r`-way synergy, the `r` leave-one-out subsets `Finset.univ.erase a`
    are pairwise distinct maximal spanning subsets, hence `r ≤ (maximalSpanningSubsets K).card`. -/
lemma le_card_maximalSpanningSubsets_of_minimalSynergy {h r : ℕ} {d : Fin r → ℕ}
    {K : (a : Fin r) → Experiment h (d a)} (hsyn : IsMinimalAllWaySynergy K) :
    r ≤ (maximalSpanningSubsets K).card := by
  classical
  let f : Fin r → Finset (Fin r) := fun a => Finset.univ.erase a
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have ha : a ∈ f b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩
    rw [← hab] at ha
    exact (Finset.notMem_erase a Finset.univ) ha
  have hf_mem : ∀ a : Fin r, f a ∈ maximalSpanningSubsets K := by
    intro a
    rw [mem_maximalSpanningSubsets_iff]
    have hne_univ : f a ≠ Finset.univ := by
      intro heq
      have : a ∈ f a := by rw [heq]; exact Finset.mem_univ a
      exact (Finset.notMem_erase a Finset.univ) this
    refine ⟨hsyn.1 (f a) hne_univ, fun D' hD' hsub => ?_⟩
    by_cases haD : a ∈ D'
    · exfalso
      have huniv : D' = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_cases hxa : x = a
        · subst hxa; exact haD
        · exact hsub (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩)
      rw [huniv] at hD'
      exact hsyn.2 hD'
    · ext x
      constructor
      · intro hx; exact hsub hx
      · intro hx
        have hxa : x ≠ a := fun h => haD (h ▸ hx)
        exact Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (maximalSpanningSubsets K).card := by
      refine Finset.card_le_card fun D hD => ?_
      rcases Finset.mem_image.mp hD with ⟨a, _, rfl⟩
      exact hf_mem a

/-! ## 2. Exact Upper Bound `1` for Binary Hypotheses (`h = 2`) -/

lemma mul_ne_zero_of_trace_mul_ne_zero {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (htr : Matrix.trace (A * B) ≠ 0) :
    A * B ≠ 0 := by
  intro h0
  apply htr
  simp [h0]

lemma mul_ne_zero_of_isPairwiseNonOrthogonal {h d : ℕ} {C : Experiment h d}
    (hC : IsPairwiseNonOrthogonal C) (i j : Fin h) :
    C i * C j ≠ 0 := by
  apply mul_ne_zero_of_trace_mul_ne_zero
  intro h0
  have hpos := hC.2.2 i j
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `h = 2`, every family of catalysts satisfying `Tr(K^a_0 K^a_1) ≠ 0` (in particular, any
    `IsPairwiseNonOrthogonal` family) shares the universal length-2 spanning word `[0, 1]` on ALL
    subsets `D ⊆ Fin r`, so `maximalSpanningSubsets K = {Finset.univ}` has cardinality `1`. -/
theorem h2_universal_spanning_word {r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment 2 (d a))
    (hno : ∀ a : Fin r, Matrix.trace (K a 0 * K a 1) ≠ 0) :
    IsSpanningWord [(0 : Fin 2), 1] ∧
    (∀ a : Fin r, matWordProd (K a) [(0 : Fin 2), 1] ≠ 0) ∧
    (∀ D : Finset (Fin r), HasCommonSpanningWord K D) ∧
    maximalSpanningSubsets K = {Finset.univ} ∧
    (maximalSpanningSubsets K).card = 1 ∧
    ¬ IsMinimalAllWaySynergy K := by
  have hspan : IsSpanningWord [(0 : Fin 2), 1] := by
    intro i; fin_cases i <;> simp
  have hword : ∀ a : Fin r, matWordProd (K a) [(0 : Fin 2), 1] ≠ 0 := by
    intro a
    rw [matWordProd_cons, matWordProd_singleton]
    exact mul_ne_zero_of_trace_mul_ne_zero (hno a)
  have hall : ∀ D : Finset (Fin r), HasCommonSpanningWord K D :=
    fun D => ⟨[(0 : Fin 2), 1], hspan, fun a _ => hword a⟩
  have hmax : maximalSpanningSubsets K = {Finset.univ} := by
    ext D
    rw [mem_maximalSpanningSubsets_iff, Finset.mem_singleton]
    constructor
    · intro hD
      exact hD.2 Finset.univ (hall Finset.univ) (Finset.subset_univ D)
    · rintro rfl
      exact ⟨hall Finset.univ, fun D' _ hsub =>
        (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x)).symm⟩
  refine ⟨hspan, hword, hall, hmax, ?_, ?_⟩
  · rw [hmax, Finset.card_singleton]
  · intro hsyn
    exact hsyn.2 (hall Finset.univ)

/-! ## 3. Spectral Projection Engine & Alternating Projection Prolongation -/

/-- Elementary Bernoulli decay: for `0 < r < 1` and `ε > 0`, `r ^ n < ε` for all `n ≥ N`. -/
lemma exists_pow_lt_of_pos_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, r ^ n < ε := by
  let δ : ℝ := (1 - r) / r
  have hδ : 0 < δ := div_pos (sub_pos.mpr hr1) hr0
  have hr_eq : r = 1 / (1 + δ) := by
    have h1 : 1 + δ = 1 / r := by
      dsimp [δ]
      field_simp [ne_of_gt hr0]
      ring
    rw [h1, one_div_one_div]
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hpos1 : 0 ≤ 1 + δ := by linarith
      have hmul : (1 + (n : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
        mul_le_mul_of_nonneg_right ih hpos1
      push_cast
      nlinarith [sq_nonneg δ]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * δ))
  refine ⟨N, fun n hn => ?_⟩
  have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hgt : 1 / (ε * δ) < (n : ℝ) := lt_of_lt_of_le hN hn_cast
  have hnd : 1 / ε < (n : ℝ) * δ := by
    have hεδ : 0 < ε * δ := mul_pos hε hδ
    have h1 := (div_lt_iff₀ hεδ).mp hgt
    exact (div_lt_iff₀ hε).mpr (by linarith)
  have hpow_gt : 1 / ε < (1 + δ) ^ n := by
    linarith [hbern n]
  have hpow_pos : 0 < (1 + δ) ^ n := pow_pos (by linarith) n
  rw [hr_eq, _root_.one_div_pow]
  have hmul_gt : 1 < ε * (1 + δ) ^ n := by
    have h1 := (div_lt_iff₀ hε).mp hpow_gt
    linarith
  exact (div_lt_iff₀ hpow_pos).mpr hmul_gt

/-- Dominant-base 1-variable exponential sum non-vanishing lemma:
    if `S ⊂ (0, ∞)` is finite and `B : ℝ → ℂ` satisfies `B x ≠ 0` for at least one `x ∈ S`,
    then `∑ x ∈ S, (x : ℂ)^n * B x ≠ 0` for all sufficiently large `n ≥ N₀`. -/
theorem exists_nat_ge_forall_exp_sum_ne_zero
    (S : Finset ℝ) (hpos : ∀ x ∈ S, 0 < x)
    (B : ℝ → ℂ) (hne : ∃ x ∈ S, B x ≠ 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (∑ x ∈ S, (x : ℂ) ^ n * B x) ≠ 0 := by
  classical
  let T := S.filter (fun x => B x ≠ 0)
  have hT_ne : T.Nonempty := by
    rcases hne with ⟨x, hxS, hxB⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxB⟩⟩
  let μ := T.max' hT_ne
  have hμT : μ ∈ T := Finset.max'_mem T hT_ne
  have hμS : μ ∈ S := (Finset.mem_filter.mp hμT).1
  have hμ_pos : 0 < μ := hpos μ hμS
  have hBμ_ne : B μ ≠ 0 := (Finset.mem_filter.mp hμT).2
  have hBμ_norm : 0 < ‖B μ‖ := norm_pos_iff.mpr hBμ_ne
  let R := T.erase μ
  let ε : ℝ := ‖B μ‖ / (2 * ((R.card : ℝ) + 1))
  have hε : 0 < ε := by
    apply div_pos hBμ_norm
    positivity
  have hterm_bound : ∀ x : ℝ, ∃ N : ℕ, x ∈ R → ∀ n ≥ N, (x / μ) ^ n * ‖B x‖ < ε := by
    intro x
    by_cases hxR : x ∈ R
    · have hxT : x ∈ T := Finset.mem_of_mem_erase hxR
      have hx_ne : x ≠ μ := Finset.ne_of_mem_erase hxR
      have hx_le : x ≤ μ := Finset.le_max' T x hxT
      have hx_lt : x < μ := lt_of_le_of_ne hx_le hx_ne
      have hx_pos : 0 < x := hpos x (Finset.mem_filter.mp hxT).1
      have hBx_pos : 0 < ‖B x‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hxT).2
      have hr0 : 0 < x / μ := div_pos hx_pos hμ_pos
      have hr1 : x / μ < 1 := (div_lt_one hμ_pos).mpr hx_lt
      obtain ⟨N, hN⟩ := exists_pow_lt_of_pos_of_lt_one hr0 hr1 (div_pos hε hBx_pos)
      exact ⟨N, fun _ n hn => (lt_div_iff₀ hBx_pos).mp (hN n hn)⟩
    · exact ⟨0, fun h => False.elim (hxR h)⟩
  choose Nfun hNfun using hterm_bound
  refine ⟨R.sup Nfun, fun n hn hsum_zero => ?_⟩
  have hsum_eq : (∑ x ∈ S, (x : ℂ) ^ n * B x) =
      (μ : ℂ) ^ n * (B μ + ∑ x ∈ R, ((x / μ : ℝ) : ℂ) ^ n * B x) := by
    have hST : (∑ x ∈ S, (x : ℂ) ^ n * B x) = ∑ x ∈ T, (x : ℂ) ^ n * B x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ S) fun x hxS hxT => ?_
      have hBx : B x = 0 := by
        by_contra hne'
        exact hxT (Finset.mem_filter.mpr ⟨hxS, hne'⟩)
      simp [hBx]
    rw [hST, ← Finset.insert_erase hμT, Finset.sum_insert (Finset.notMem_erase μ T)]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos)
    push_cast
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hμC)]
  rw [hsum_eq] at hsum_zero
  have hμn_ne : (μ : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos))
  have hinner_zero : B μ + (∑ x ∈ R, ((x / μ : ℝ) : ℂ) ^ n * B x) = 0 :=
    (mul_eq_zero.mp hsum_zero).resolve_left hμn_ne
  have hBμ_eq : B μ = -(∑ x ∈ R, ((x / μ : ℝ) : ℂ) ^ n * B x) := eq_neg_of_add_eq_zero_left hinner_zero
  have hnorm_tail : ‖∑ x ∈ R, ((x / μ : ℝ) : ℂ) ^ n * B x‖ ≤ (R.card : ℝ) * ε := by
    calc ‖∑ x ∈ R, ((x / μ : ℝ) : ℂ) ^ n * B x‖
        ≤ ∑ x ∈ R, ‖((x / μ : ℝ) : ℂ) ^ n * B x‖ := norm_sum_le R _
      _ ≤ ∑ _x ∈ R, ε := by
          refine Finset.sum_le_sum fun x hxR => ?_
          have hxT : x ∈ T := Finset.mem_of_mem_erase hxR
          have hx_pos : 0 < x := hpos x (Finset.mem_filter.mp hxT).1
          have hdiv_nn : 0 ≤ x / μ := le_of_lt (div_pos hx_pos hμ_pos)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hdiv_nn]
          exact le_of_lt (hNfun x hxR n (le_trans (Finset.le_sup hxR) hn))
      _ = (R.card : ℝ) * ε := by simp
  have hnorm_eq : ‖B μ‖ = ‖∑ x ∈ R, ((x / μ : ℝ) : ℂ) ^ n * B x‖ := by
    rw [hBμ_eq, norm_neg]
  have hlt : (R.card : ℝ) * ε < ‖B μ‖ := by
    dsimp [ε]
    have hden : 0 < 2 * ((R.card : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    have hcard_nn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

/-! ### Basis-Independent Hermitian Functional Calculus and Positive Spectral Projections -/

lemma eigenvectorUnitary_mul_conjTranspose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).2

lemma conjTranspose_mul_eigenvectorUnitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hA.eigenvectorUnitary.2).1

lemma spectral_decomp_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ = A := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem.symm

/-- Real-valued spectral functional calculus `f(A) = U diag(f(λ_i)) Uᴴ` on Hermitian matrices. -/
def matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ

lemma isHermitian_matCFC {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (matCFC hA f).IsHermitian := by
  simp only [matCFC, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  simp

lemma matCFC_id {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matCFC hA (fun x => x) = A :=
  spectral_decomp_eq hA

lemma matCFC_const_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matCFC hA (fun _ => 0) = 0 := by
  simp [matCFC]

lemma matCFC_const_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    matCFC hA (fun _ => 1) = 1 := by
  simp only [matCFC, Complex.ofReal_one, diagonal_one, Matrix.mul_one,
    eigenvectorUnitary_mul_conjTranspose]

lemma matCFC_add {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matCFC hA f + matCFC hA g = matCFC hA (fun x => f x + g x) := by
  unfold matCFC
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

lemma matCFC_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    (c : ℂ) • matCFC hA f = matCFC hA (fun x => c * f x) := by
  unfold matCFC
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

lemma matCFC_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) :
    (∑ a ∈ s, matCFC hA (f a)) = matCFC hA (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (matCFC_const_zero hA).symm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, matCFC_add]
    congr 1
    ext x
    rw [Finset.sum_insert ha]

lemma matCFC_mul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matCFC hA f * matCFC hA g = matCFC hA (fun x => f x * g x) := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.eigenvectorUnitary
  calc matCFC hA f * matCFC hA g
      = U * (Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *
          (Uᴴ * U) *
          Matrix.diagonal (fun i => ((g (hA.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
        simp only [matCFC, U, Matrix.mul_assoc]
    _ = matCFC hA (fun x => f x * g x) := by
        rw [conjTranspose_mul_eigenvectorUnitary, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        simp only [matCFC, U, Complex.ofReal_mul]

lemma matCFC_pow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (n : ℕ) :
    A ^ n = matCFC hA (fun x => x ^ n) := by
  induction n with
  | zero =>
    simpa using (matCFC_const_one hA).symm
  | succ n ih =>
    calc A ^ (n + 1)
        = A ^ n * A := pow_succ A n
      _ = matCFC hA (fun x => x ^ n) * matCFC hA (fun x => x) := by
            rw [ih]
            exact congrArg (matCFC hA (fun x => x ^ n) * ·) (matCFC_id hA).symm
      _ = matCFC hA (fun x => x ^ (n + 1)) := by
            rw [matCFC_mul]
            congr 1

lemma eigenvalues_nonneg_of_isPSD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (k : Fin d) :
    0 ≤ hA.1.eigenvalues k := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary
  let v : Fin d → ℂ := U *ᵥ Pi.single k 1
  have hv := hA.2 v
  have hU : Uᴴ *ᵥ v = Pi.single k 1 := by
    dsimp [v]
    rw [mulVec_mulVec, conjTranspose_mul_eigenvectorUnitary, one_mulVec]
  rw [← spectral_decomp_eq hA.1, vecQuad_conj, hU, vecQuad_stdBasis] at hv
  simpa using hv

lemma eigenvalues_pos_of_isPD {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (k : Fin d) :
    0 < hA.1.eigenvalues k := by
  let U : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary
  let v : Fin d → ℂ := U *ᵥ Pi.single k 1
  have hU : Uᴴ *ᵥ v = Pi.single k 1 := by
    dsimp [v]
    rw [mulVec_mulVec, conjTranspose_mul_eigenvectorUnitary, one_mulVec]
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : (Uᴴ *ᵥ v) k = 0 := by simp [h0]
    rw [hU] at h1
    simp at h1
  have hv := hA.2 v hv_ne
  rw [← spectral_decomp_eq hA.1, vecQuad_conj, hU, vecQuad_stdBasis] at hv
  simpa using hv

/-- Total orthogonal eigenspace projection of Hermitian matrix `A` onto eigenvalue `μ`. -/
def specProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  matCFC hA (fun x => if x = μ then 1 else 0)

lemma isHermitian_specProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (μ : ℝ) :
    (specProj hA μ).IsHermitian :=
  isHermitian_matCFC hA _

lemma specProj_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (μ : ℝ) :
    specProj hA μ * specProj hA μ = specProj hA μ := by
  unfold specProj
  rw [matCFC_mul]
  congr 1
  ext x
  by_cases h : x = μ <;> simp [h]

lemma specProj_zero_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    specProj hA 0 * A = 0 := by
  unfold specProj
  calc matCFC hA (fun x => if x = 0 then 1 else 0) * A
      = matCFC hA (fun x => if x = 0 then 1 else 0) * matCFC hA (fun x => x) :=
          congrArg (matCFC hA (fun x => if x = 0 then 1 else 0) * ·) (matCFC_id hA).symm
    _ = matCFC hA (fun _ => 0) := by
          rw [matCFC_mul]
          congr 1
          ext x
          by_cases h : x = 0 <;> simp [h]
    _ = 0 := matCFC_const_zero hA

/-- Finite set of strictly positive eigenvalues of a Hermitian matrix `A`. -/
def posSpec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) : Finset ℝ := by
  classical
  exact (Finset.univ.image hA.eigenvalues).filter (0 < ·)

lemma pos_of_mem_posSpec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} {μ : ℝ} (hμ : μ ∈ posSpec hA) :
    0 < μ := by
  classical
  exact (Finset.mem_filter.mp hμ).2

/-- Spectral power expansion for PSD operators: for every `n ≥ 1`,
    `A ^ n = ∑ μ ∈ posSpec A, μ ^ n • specProj A μ`. -/
lemma pow_eq_sum_posSpec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) {n : ℕ} (hn : 1 ≤ n) :
    A ^ n = ∑ μ ∈ posSpec hA.1, ((μ : ℂ) ^ n) • specProj hA.1 μ := by
  classical
  have hcast : ∀ μ : ℝ, ((μ : ℂ) ^ n) • specProj hA.1 μ =
      matCFC hA.1 (fun x => μ ^ n * (if x = μ then 1 else 0)) := by
    intro μ
    have hc : ((μ : ℂ) ^ n) = ((μ ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hc]
    exact matCFC_smul_real hA.1 (μ ^ n) _
  simp_rw [hcast, matCFC_sum, matCFC_pow hA.1 n]
  unfold matCFC
  congr 2
  refine congrArg Matrix.diagonal (funext fun k => ?_)
  congr 1
  let lam := hA.1.eigenvalues k
  have hlam_nn : 0 ≤ lam := eigenvalues_nonneg_of_isPSD hA k
  change lam ^ n = ∑ a ∈ posSpec hA.1, a ^ n * (if lam = a then 1 else 0)
  by_cases hpos : 0 < lam
  · have hmem : lam ∈ posSpec hA.1 := by
      simp [posSpec, lam, hpos]
    rw [Finset.sum_eq_single lam]
    · simp
    · intro μ _ hμ_ne
      simp [Ne.symm hμ_ne]
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : lam = 0 := le_antisymm (not_lt.mp hpos) hlam_nn
    have h0pow : lam ^ n = 0 := by
      rw [hzero]
      exact zero_pow (Nat.ne_of_gt hn)
    rw [h0pow]
    symm
    refine Finset.sum_eq_zero fun μ hμ => ?_
    have hμ_pos : 0 < μ := pos_of_mem_posSpec hμ
    have hne : lam ≠ μ := by linarith
    simp [hne]

/-- Resolution of the identity for a PSD operator: `I = E_0 + ∑_{μ ∈ posSpec A} E_μ`. -/
lemma one_eq_specProj_zero_add_sum_posSpec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) :
    (1 : Matrix (Fin d) (Fin d) ℂ) =
      specProj hA.1 0 + ∑ μ ∈ posSpec hA.1, specProj hA.1 μ := by
  classical
  unfold specProj
  rw [matCFC_sum, matCFC_add, ← matCFC_const_one hA.1]
  unfold matCFC
  congr 2
  refine congrArg Matrix.diagonal (funext fun k => ?_)
  congr 1
  let lam := hA.1.eigenvalues k
  have hlam_nn : 0 ≤ lam := eigenvalues_nonneg_of_isPSD hA k
  by_cases hpos : 0 < lam
  · have hne0 : lam ≠ 0 := ne_of_gt hpos
    have hmem : lam ∈ posSpec hA.1 := by simp [posSpec, lam, hpos]
    change (1 : ℝ) = (if lam = 0 then 1 else 0) + ∑ a ∈ posSpec hA.1, (if lam = a then 1 else 0)
    simp only [hne0, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single lam]
    · simp
    · intro μ _ hμ; simp [Ne.symm hμ]
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : lam = 0 := le_antisymm (not_lt.mp hpos) hlam_nn
    change (1 : ℝ) = (if lam = 0 then 1 else 0) + ∑ a ∈ posSpec hA.1, (if lam = a then 1 else 0)
    rw [hzero]
    simp only [↓reduceIte]
    have hsum0 : (∑ a ∈ posSpec hA.1, (if (0 : ℝ) = a then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun μ hμ => ?_
      have hne : (0 : ℝ) ≠ μ := ne_of_lt (pos_of_mem_posSpec hμ)
      simp [hne]
    linarith

lemma eq_zero_of_mul_conjTranspose_eq_zero {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (h : X * Xᴴ = 0) : X = 0 := by
  ext i j
  have hii := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.zero_apply, RCLike.star_def,
    Complex.mul_conj] at hii
  have hre := congrArg Complex.re hii
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (X i k))).mp hre
  exact Complex.normSq_eq_zero.mp (hall j (Finset.mem_univ j))

/-- **Alternating Orthogonal Projection Prolongation Core Lemma (`h = 4` Engine)**:
    If `P, Q` are Hermitian idempotent projections (`Pᴴ = P, P² = P, Qᴴ = Q, Q² = Q`) and
    `U P Q V ≠ 0`, then:
    1. `U (P Q)^{n+1} V = U (P Q P)^n P Q V` for all `n ∈ ℕ`, and
    2. There exists `N₀ ∈ ℕ` such that `U (P Q)^{n+1} V ≠ 0` for all `n ≥ N₀`. -/
theorem alternating_proj_prolongation {d : ℕ}
    (U P Q V : Matrix (Fin d) (Fin d) ℂ)
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P)
    (hQ_herm : Q.IsHermitian) (hQ_idem : Q * Q = Q)
    (h_ne : U * P * Q * V ≠ 0) :
    (∀ n : ℕ, U * (P * Q) ^ (n + 1) * V = U * (P * Q * P) ^ n * P * Q * V) ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀, U * (P * Q) ^ (n + 1) * V ≠ 0 := by
  have hpow_id : ∀ n : ℕ, (P * Q) ^ (n + 1) = (P * Q * P) ^ n * (P * Q) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (P * Q) (n + 1), ih]
      calc ((P * Q * P) ^ n * (P * Q)) * (P * Q)
          = (P * Q * P) ^ n * ((P * Q * P) * (P * Q)) := by
              simp only [Matrix.mul_assoc]
              rw [show P * (Q * (P * (P * Q))) = P * (Q * (P * Q)) by
                rw [← Matrix.mul_assoc P P Q, hP_idem]]
        _ = ((P * Q * P) ^ n * (P * Q * P)) * (P * Q) := by
              rw [← Matrix.mul_assoc ((P * Q * P) ^ n) (P * Q * P) (P * Q)]
        _ = (P * Q * P) ^ (n + 1) * (P * Q) := by rw [← pow_succ]
  have hid : ∀ n : ℕ, U * (P * Q) ^ (n + 1) * V = U * (P * Q * P) ^ n * P * Q * V := by
    intro n
    rw [hpow_id n]
    simp only [Matrix.mul_assoc]
  refine ⟨hid, ?_⟩
  let M : Matrix (Fin d) (Fin d) ℂ := P * Q * P
  have hM_fac : M = (P * Q) * (P * Q)ᴴ := by
    dsimp [M]
    rw [conjTranspose_mul, hP_herm.eq, hQ_herm.eq]
    calc P * Q * P = P * (Q * Q) * P := by rw [hQ_idem]
      _ = (P * Q) * (Q * P) := by simp [Matrix.mul_assoc]
  have hM_psd : IsPSD M := by
    rw [hM_fac]
    exact isPSD_mul_conjTranspose (P * Q)
  let E₀ := specProj hM_psd.1 0
  have hE₀_M : E₀ * M = 0 := specProj_zero_mul_self hM_psd.1
  have hE₀_PQ : E₀ * (P * Q) = 0 := by
    apply eq_zero_of_mul_conjTranspose_eq_zero
    calc (E₀ * (P * Q)) * (E₀ * (P * Q))ᴴ
        = E₀ * ((P * Q) * (P * Q)ᴴ) * E₀ᴴ := by simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = (E₀ * M) * E₀ᴴ := by rw [← hM_fac]
      _ = 0 := by rw [hE₀_M, Matrix.zero_mul]
  have hexpand : ∀ n : ℕ, U * M ^ n * P * Q * V =
      ∑ μ ∈ posSpec hM_psd.1, ((μ : ℂ) ^ n) • (U * specProj hM_psd.1 μ * P * Q * V) := by
    intro n
    cases n with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, one_smul]
      have h1 := one_eq_specProj_zero_add_sum_posSpec hM_psd
      calc U * P * Q * V
          = U * ((1 : Matrix (Fin d) (Fin d) ℂ) * (P * Q)) * V := by simp [Matrix.mul_assoc]
        _ = U * ((E₀ + ∑ μ ∈ posSpec hM_psd.1, specProj hM_psd.1 μ) * (P * Q)) * V := by
              rw [← h1]
        _ = U * (E₀ * (P * Q) + (∑ μ ∈ posSpec hM_psd.1, specProj hM_psd.1 μ) * (P * Q)) * V := by
              rw [Matrix.add_mul]
        _ = ∑ μ ∈ posSpec hM_psd.1, U * specProj hM_psd.1 μ * P * Q * V := by
              rw [hE₀_PQ, zero_add, Finset.sum_mul, Matrix.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => ?_
              simp [Matrix.mul_assoc]
    | succ k =>
      rw [pow_eq_sum_posSpec hM_psd (Nat.succ_le_succ (Nat.zero_le k))]
      rw [Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [Matrix.mul_assoc]
  have ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : Fin d, (U * P * Q * V) i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h_ne (Matrix.ext hall)
  have hsum0 : (∑ μ ∈ posSpec hM_psd.1, (U * specProj hM_psd.1 μ * P * Q * V) i₀ j₀) ≠ 0 := by
    have h0 := congrFun (congrFun (hexpand 0) i₀) j₀
    simp only [pow_zero, Matrix.mul_one, one_smul, Matrix.sum_apply] at h0
    rw [← h0]
    exact hij₀
  have hne_coeff : ∃ μ ∈ posSpec hM_psd.1, (U * specProj hM_psd.1 μ * P * Q * V) i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum0 (Finset.sum_eq_zero hall)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge_forall_exp_sum_ne_zero
    (posSpec hM_psd.1) (fun _ hμ => pos_of_mem_posSpec hμ)
    (fun μ => (U * specProj hM_psd.1 μ * P * Q * V) i₀ j₀) hne_coeff
  refine ⟨N₀, fun n hn hzero => ?_⟩
  rw [hid n] at hzero
  have hentry := congrFun (congrFun hzero i₀) j₀
  rw [hexpand n] at hentry
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hentry
  exact hN₀ n hn hentry

/-! ### Simultaneous Multiplicity Inflation via Positive Spectral Projections -/

/-- Inflate a base word `W` by positive integer multiplicities `mult` at each position. -/
def inflateWord {h : ℕ} : List (Fin h) → List ℕ → List (Fin h)
  | [], _ => []
  | _, [] => []
  | i :: W, n :: mult => List.replicate n i ++ inflateWord W mult

lemma mem_inflateWord_of_mem {h : ℕ} :
    ∀ {W : List (Fin h)} {mult : List ℕ} {x : Fin h},
      mult.length = W.length → (∀ n ∈ mult, 1 ≤ n) → x ∈ W → x ∈ inflateWord W mult
  | [], _, _, _, _, hx => by cases hx
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | i :: W, n :: mult, x, hlen, hpos, hx => by
    simp only [inflateWord, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hxW
    · left
      have hn : n ≠ 0 := Nat.ne_of_gt (hpos n List.mem_cons_self)
      exact List.mem_replicate.mpr ⟨hn, rfl⟩
    · right
      exact mem_inflateWord_of_mem (Nat.succ.inj hlen)
        (fun m hm => hpos m (List.mem_cons_of_mem _ hm)) hxW

lemma matWordProd_inflateWord_cons {h d : ℕ} (M : Experiment h d)
    (i : Fin h) (W : List (Fin h)) (n : ℕ) (mult : List ℕ) :
    matWordProd M (inflateWord (i :: W) (n :: mult)) =
      (M i) ^ n * matWordProd M (inflateWord W mult) := by
  simp [inflateWord, matWordProd_append, matWordProd_replicate]

/-- `IsSpecProjProd M hM W V` means `V` is an ordered product of positive spectral projections
    of `M (W[0]), ..., M (W[s-1])`. -/
inductive IsSpecProjProd {h d : ℕ} (M : Experiment h d) (hM : ∀ i, IsPSD (M i)) :
    List (Fin h) → Matrix (Fin d) (Fin d) ℂ → Prop
  | nil : IsSpecProjProd M hM [] 1
  | cons {i : Fin h} {W : List (Fin h)} {V : Matrix (Fin d) (Fin d) ℂ}
      (μ : ℝ) (hμ : μ ∈ posSpec (hM i).1) (hV : IsSpecProjProd M hM W V) :
      IsSpecProjProd M hM (i :: W) (specProj (hM i).1 μ * V)

lemma isSpecProjProd_replicate_pair {h d : ℕ} {M : Experiment h d} {hM : ∀ i, IsPSD (M i)}
    {p q : Fin h} {μ_p μ_q : ℝ} (hp : μ_p ∈ posSpec (hM p).1) (hq : μ_q ∈ posSpec (hM q).1)
    {tail : List (Fin h)} {V : Matrix (Fin d) (Fin d) ℂ} (hV : IsSpecProjProd M hM tail V) :
    ∀ k : ℕ, IsSpecProjProd M hM ((List.replicate k [p, q]).flatten ++ tail)
      ((specProj (hM p).1 μ_p * specProj (hM q).1 μ_q) ^ k * V)
  | 0 => by simpa using hV
  | k + 1 => by
    have ih := isSpecProjProd_replicate_pair hp hq hV k
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    have hstep := IsSpecProjProd.cons μ_p hp (IsSpecProjProd.cons μ_q hq ih)
    simpa [pow_succ', Matrix.mul_assoc] using hstep

/-- Every non-zero inflated word product yields a non-zero positive spectral projection product. -/
lemma exists_isSpecProjProd_of_inflateWord {h d : ℕ} {M : Experiment h d}
    (hM : ∀ i, IsPSD (M i)) :
    ∀ (W : List (Fin h)) (mult : List ℕ) (L : Matrix (Fin d) (Fin d) ℂ),
      mult.length = W.length →
      (∀ n ∈ mult, 1 ≤ n) →
      L * matWordProd M (inflateWord W mult) ≠ 0 →
      ∃ V, IsSpecProjProd M hM W V ∧ L * V ≠ 0
  | [], [], L, _, _, hne => by
    refine ⟨1, IsSpecProjProd.nil, ?_⟩
    simpa [inflateWord] using hne
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | i :: W, n :: mult, L, hlen, hpos, hne => by
    rw [matWordProd_inflateWord_cons, ← Matrix.mul_assoc] at hne
    have hn1 : 1 ≤ n := hpos n List.mem_cons_self
    rw [pow_eq_sum_posSpec (hM i) hn1, Matrix.mul_sum, Finset.sum_mul] at hne
    have ⟨μ, hμ, hμ_ne⟩ : ∃ μ ∈ posSpec (hM i).1,
        (L * (((μ : ℂ) ^ n) • specProj (hM i).1 μ)) * matWordProd M (inflateWord W mult) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.sum_eq_zero hall)
    have hne' : (L * specProj (hM i).1 μ) * matWordProd M (inflateWord W mult) ≠ 0 := by
      intro h0
      apply hμ_ne
      rw [Matrix.mul_smul, Matrix.smul_mul, h0, smul_zero]
    obtain ⟨V', hV', hLV'⟩ := exists_isSpecProjProd_of_inflateWord hM W mult
      (L * specProj (hM i).1 μ) (Nat.succ.inj hlen)
      (fun m hm => hpos m (List.mem_cons_of_mem _ hm)) hne'
    exact ⟨specProj (hM i).1 μ * V', IsSpecProjProd.cons μ hμ hV',
      by simpa [Matrix.mul_assoc] using hLV'⟩

/-- **Simultaneous Multiplicity Lemma**: if each catalyst `a ∈ D` admits a non-zero positive
    spectral projection product along the same reduced word `W`, then there exists a single
    tuple of positive integer multiplicities `mult` (all `≥ 1`) making `inflateWord W mult`
    non-zero for ALL `a ∈ D` simultaneously. -/
theorem exists_common_mult_of_isSpecProjProd {h r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment h (d a))
    (hPSD : ∀ a : Fin r, ∀ i : Fin h, IsPSD (K a i))
    (D : Finset (Fin r)) :
    ∀ (W : List (Fin h)) (L : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) ℂ),
      (∀ a ∈ D, ∃ V, IsSpecProjProd (K a) (hPSD a) W V ∧ L a * V ≠ 0) →
      ∃ mult : List ℕ, mult.length = W.length ∧ (∀ n ∈ mult, 1 ≤ n) ∧
        ∀ a ∈ D, L a * matWordProd (K a) (inflateWord W mult) ≠ 0 := by
  intro W
  induction W with
  | nil =>
    intro L hall
    refine ⟨[], rfl, ?_, ?_⟩
    · intro n hn; cases hn
    · intro a ha
      rcases hall a ha with ⟨V, hV, hLV⟩
      cases hV
      simpa [inflateWord] using hLV
  | cons i W ih =>
    intro L hall
    classical
    have hex : ∀ a : Fin r, ∃ (μ : ℝ) (V' : Matrix (Fin (d a)) (Fin (d a)) ℂ),
        a ∈ D → μ ∈ posSpec (hPSD a i).1 ∧ IsSpecProjProd (K a) (hPSD a) W V' ∧
          (L a * specProj (hPSD a i).1 μ) * V' ≠ 0 := by
      intro a
      by_cases ha : a ∈ D
      · rcases hall a ha with ⟨V, hV, hLV⟩
        cases hV with
        | cons μ hμ hV' =>
          exact ⟨μ, _, fun _ => ⟨hμ, hV', by simpa [Matrix.mul_assoc] using hLV⟩⟩
      · exact ⟨0, 0, fun h => False.elim (ha h)⟩
    choose μ_f V'_f h_f using hex
    let L' : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) ℂ :=
      fun a => L a * specProj (hPSD a i).1 (μ_f a)
    obtain ⟨mult', hlen', hpos', hmult'⟩ := ih L'
      (fun a ha => ⟨V'_f a, (h_f a ha).2.1, (h_f a ha).2.2⟩)
    let R : (a : Fin r) → Matrix (Fin (d a)) (Fin (d a)) ℂ :=
      fun a => matWordProd (K a) (inflateWord W mult')
    have hN_ex : ∀ a : Fin r, ∃ N_a : ℕ,
        a ∈ D → ∀ n ≥ N_a, 1 ≤ n → L a * ((K a i) ^ n * R a) ≠ 0 := by
      intro a
      by_cases ha : a ∈ D
      · have hne_a : (L a * specProj (hPSD a i).1 (μ_f a)) * R a ≠ 0 := hmult' a ha
        have ⟨r₀, c₀, hrc⟩ : ∃ r₀ c₀, ((L a * specProj (hPSD a i).1 (μ_f a)) * R a) r₀ c₀ ≠ 0 := by
          by_contra h0; push Not at h0; exact hne_a (Matrix.ext h0)
        obtain ⟨N_a, hN_a⟩ := exists_nat_ge_forall_exp_sum_ne_zero
          (posSpec (hPSD a i).1) (fun _ hμ => pos_of_mem_posSpec hμ)
          (fun μ => ((L a * specProj (hPSD a i).1 μ) * R a) r₀ c₀)
          ⟨μ_f a, (h_f a ha).1, hrc⟩
        refine ⟨N_a, fun _ n hn hn1 hzero => ?_⟩
        rw [pow_eq_sum_posSpec (hPSD a i) hn1, Finset.sum_mul, Matrix.mul_sum] at hzero
        have hentry := congrFun (congrFun hzero r₀) c₀
        simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
          smul_eq_mul, Matrix.zero_apply] at hentry
        exact hN_a n hn (by simpa [Matrix.mul_assoc] using hentry)
      · exact ⟨0, fun h => False.elim (ha h)⟩
    choose Nfun hNfun using hN_ex
    let n₀ : ℕ := max 1 (D.sup Nfun)
    have hn₀_ge1 : 1 ≤ n₀ := le_max_left _ _
    refine ⟨n₀ :: mult', by simp [hlen'], ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact hn₀_ge1
      · exact hpos' m hm'
    · intro a ha
      rw [matWordProd_inflateWord_cons]
      exact hNfun a ha n₀ (le_trans (Finset.le_sup ha) (le_max_right _ _)) hn₀_ge1

/-! ## 4. Shortest Spanning Subword Extraction and Exact Upper Bounds for `h = 3` and `h = 4` -/

/-- Extraction of a minimal-length spanning contiguous subword (infix) of any spanning word `w`
    when `2 ≤ h`: the extracted infix has the form `first :: mid ++ [last]` where `first ≠ last`,
    `first ∉ mid`, and `last ∉ mid`. -/
lemma exists_minimal_spanning_infix {h : ℕ} (hh : 2 ≤ h)
    {w : List (Fin h)} (hw : IsSpanningWord w) :
    ∃ (first last : Fin h) (mid : List (Fin h)),
      (first :: (mid ++ [last])) <:+: w ∧
      IsSpanningWord (first :: (mid ++ [last])) ∧
      first ≠ last ∧ first ∉ mid ∧ last ∉ mid := by
  classical
  have hex : ∃ k : ℕ, ∃ v : List (Fin h), v <:+: w ∧ IsSpanningWord v ∧ v.length = k :=
    ⟨w.length, w, List.infix_refl w, hw, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨v, hv_inf, hv_span, hv_len⟩ := Nat.find_spec hex
  have hmin : ∀ u : List (Fin h), u <:+: w → IsSpanningWord u → k₀ ≤ u.length := by
    intro u hu_inf hu_span
    exact Nat.find_min' hex ⟨u, hu_inf, hu_span, rfl⟩
  have h01 : (⟨0, by omega⟩ : Fin h) ≠ ⟨1, by omega⟩ := by simp
  have hv_ge2 : 2 ≤ v.length := by
    have h0 : (⟨0, by omega⟩ : Fin h) ∈ v := hv_span _
    have h1 : (⟨1, by omega⟩ : Fin h) ∈ v := hv_span _
    cases v with
    | nil => cases h0
    | cons a tail =>
      cases tail with
      | nil =>
        simp only [List.mem_singleton] at h0 h1
        exact False.elim (h01 (h0.trans h1.symm))
      | cons b rest =>
        simp
  cases v with
  | nil => simp at hv_ge2
  | cons first rest =>
    have hrest_ne : rest ≠ [] := by
      intro hnil; subst hnil; simp at hv_ge2
    let mid : List (Fin h) := rest.dropLast
    let last : Fin h := rest.getLast hrest_ne
    have hrest_eq : rest = mid ++ [last] := (List.dropLast_append_getLast hrest_ne).symm
    rw [hrest_eq] at hv_inf hv_span hv_len
    have hfirst_not_tail : first ∉ mid ++ [last] := by
      intro hmem
      have hsub_span : IsSpanningWord (mid ++ [last]) := by
        intro i
        rcases List.mem_cons.mp (hv_span i) with rfl | hi
        · exact hmem
        · exact hi
      have hsub_inf : (mid ++ [last]) <:+: w := by
        rcases hv_inf with ⟨s, t, hst⟩
        exact ⟨s ++ [first], t, by simpa [List.append_assoc] using hst⟩
      have hle := hmin (mid ++ [last]) hsub_inf hsub_span
      dsimp only [k₀] at hle
      rw [← hv_len] at hle
      simp at hle
    have hlast_not_init : last ∉ first :: mid := by
      intro hmem
      have hsub_span : IsSpanningWord (first :: mid) := by
        intro i
        have hi := hv_span i
        rw [← List.cons_append] at hi
        rcases List.mem_append.mp hi with hi1 | hi2
        · exact hi1
        · simp only [List.mem_singleton] at hi2
          subst hi2
          exact hmem
      have hsub_inf : (first :: mid) <:+: w := by
        rcases hv_inf with ⟨s, t, hst⟩
        refine ⟨s, last :: t, ?_⟩
        simpa [List.cons_append, List.append_assoc] using hst
      have hle := hmin (first :: mid) hsub_inf hsub_span
      dsimp only [k₀] at hle
      rw [← hv_len] at hle
      simp at hle
    simp only [List.mem_append, List.mem_singleton, not_or] at hfirst_not_tail
    simp only [List.mem_cons, not_or] at hlast_not_init
    exact ⟨first, last, mid, hv_inf, hv_span,
      hfirst_not_tail.2, hfirst_not_tail.1, hlast_not_init.2⟩

/-- Oriented minimal spanning word extraction for Hermitian experiment families:
    from any common spanning word `w` for `D`, extracts `first < last` and `mid` with
    `first ∉ mid`, `last ∉ mid`, `IsSpanningWord (first :: mid ++ [last])`, and non-zero
    product on `first :: mid ++ [last]` for every `a ∈ D`. -/
lemma exists_oriented_minimal_spanning_word {h r : ℕ} (hh : 2 ≤ h) {d : Fin r → ℕ}
    {K : (a : Fin r) → Experiment h (d a)}
    (hHerm : ∀ a ∈ (Finset.univ : Finset (Fin r)), ∀ i : Fin h, (K a i).IsHermitian)
    {D : Finset (Fin r)} (hD : HasCommonSpanningWord K D) :
    ∃ (first last : Fin h) (mid : List (Fin h)),
      first < last ∧ first ∉ mid ∧ last ∉ mid ∧
      IsSpanningWord (first :: (mid ++ [last])) ∧
      ∀ a ∈ D, matWordProd (K a) (first :: (mid ++ [last])) ≠ 0 := by
  rcases hD with ⟨w, hw_span, hw_ne⟩
  obtain ⟨first, last, mid, hinf, hspan, hne_fl, hfirst_mid, hlast_mid⟩ :=
    exists_minimal_spanning_infix hh hw_span
  have hne_sub : ∀ a ∈ D, matWordProd (K a) (first :: (mid ++ [last])) ≠ 0 :=
    fun a ha => matWordProd_ne_zero_of_infix hinf (hw_ne a ha)
  rcases lt_or_gt_of_ne hne_fl with hlt | hgt
  · exact ⟨first, last, mid, hlt, hfirst_mid, hlast_mid, hspan, hne_sub⟩
  · have hrev_eq : (first :: (mid ++ [last])).reverse = last :: (mid.reverse ++ [first]) := by
      simp [List.reverse_append]
    refine ⟨last, first, mid.reverse, hgt, ?_, ?_, ?_, ?_⟩
    · simpa using hlast_mid
    · simpa using hfirst_mid
    · rw [← hrev_eq, isSpanningWord_reverse_iff]
      exact hspan
    · intro a ha
      rw [← hrev_eq, matWordProd_reverse_ne_zero_iff (hHerm a (Finset.mem_univ a))]
      exact hne_sub a ha

/-! ### Exact Upper Bound `3` for Triple Hypotheses (`h = 3`) -/

/-- The 3 canonical reduced spanning words of length 3 for `h = 3` (`first < last`). -/
def record3Word : Fin 3 → List (Fin 3)
  | 0 => [0, 2, 1]
  | 1 => [0, 1, 2]
  | 2 => [1, 0, 2]

lemma isSpanningWord_record3Word (c : Fin 3) : IsSpanningWord (record3Word c) := by
  intro i; fin_cases c <;> fin_cases i <;> decide

lemma list_eq_replicate_of_forall_eq {α : Type*} {x : α} :
    ∀ {L : List α}, (∀ y ∈ L, y = x) → L = List.replicate L.length x
  | [], _ => rfl
  | y :: L, hall => by
    have hy : y = x := hall y List.mem_cons_self
    subst hy
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact list_eq_replicate_of_forall_eq (fun z hz => hall z (List.mem_cons_of_mem _ hz))

lemma classify_oriented_word_h3 {first last : Fin 3} {mid : List (Fin 3)}
    (hlt : first < last) (hf : first ∉ mid) (hl : last ∉ mid)
    (hspan : IsSpanningWord (first :: (mid ++ [last]))) :
    ∃ (c : Fin 3) (k : ℕ), 1 ≤ k ∧
      (first :: (mid ++ [last])) = inflateWord (record3Word c) [1, k, 1] := by
  have ⟨c, m, hflm, hmf, hml, huniq⟩ : ∃ (c : Fin 3) (m : Fin 3),
      record3Word c = [first, m, last] ∧ m ≠ first ∧ m ≠ last ∧
      ∀ x : Fin 3, x ≠ first → x ≠ last → x = m := by
    fin_cases first <;> fin_cases last
    all_goals try (exfalso; exact Nat.not_lt.mpr (by decide) (Fin.lt_def.mp hlt))
    · refine ⟨0, 2, rfl, by decide, by decide, fun x hx0 hx1 => ?_⟩
      fin_cases x <;> first | rfl | contradiction
    · refine ⟨1, 1, rfl, by decide, by decide, fun x hx0 hx2 => ?_⟩
      fin_cases x <;> first | rfl | contradiction
    · refine ⟨2, 0, rfl, by decide, by decide, fun x hx1 hx2 => ?_⟩
      fin_cases x <;> first | rfl | contradiction
  have hall_m : ∀ y ∈ mid, y = m := by
    intro y hy
    exact huniq y (fun h => hf (h ▸ hy)) (fun h => hl (h ▸ hy))
  have hm_in_mid : m ∈ mid := by
    have hm_all := hspan m
    rcases List.mem_cons.mp hm_all with h1 | hrest
    · exact False.elim (hmf h1)
    · rcases List.mem_append.mp hrest with h2 | h3
      · exact h2
      · simp only [List.mem_singleton] at h3
        exact False.elim (hml h3)
  have hk_ge1 : 1 ≤ mid.length := by
    cases mid with
    | nil => cases hm_in_mid
    | cons _ _ => simp
  refine ⟨c, mid.length, hk_ge1, ?_⟩
  rw [hflm]
  have hmid_rep := list_eq_replicate_of_forall_eq hall_m
  conv_lhs => rw [hmid_rep]
  simp [inflateWord]

/-- **`h = 3` Exact Maximal Synergy Bound (`≤ 3`)**:
    For any finite-dimensional family of `r` valid 3-hypothesis catalysts `K^1, ..., K^r`,
    the number of maximal subsets supporting a common spanning word is at most `3`,
    and any minimal `r`-way synergy ensemble satisfies `r ≤ 3`. -/
theorem h3_maximal_spanning_subsets_card_le_three {r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment 3 (d a))
    (hValid : ∀ a : Fin r, IsValidExperiment (K a)) :
    (maximalSpanningSubsets K).card ≤ 3 ∧
    (IsMinimalAllWaySynergy K → r ≤ 3) := by
  classical
  have hPSD : ∀ a : Fin r, ∀ i : Fin 3, IsPSD (K a i) := fun a i => (hValid a i).1
  have hHerm : ∀ a ∈ (Finset.univ : Finset (Fin r)), ∀ i : Fin 3, (K a i).IsHermitian :=
    fun a _ i => (hPSD a i).1
  let F : Fin 3 → Finset (Fin r) := fun c =>
    Finset.univ.filter (fun a => ∃ V, IsSpecProjProd (K a) (hPSD a) (record3Word c) V ∧ 1 * V ≠ 0)
  have hF_valid : ∀ c : Fin 3, HasCommonSpanningWord K (F c) := by
    intro c
    obtain ⟨mult, hlen, hpos, hprod⟩ := exists_common_mult_of_isSpecProjProd K hPSD (F c)
      (record3Word c) (fun _ => 1) (fun a ha => (Finset.mem_filter.mp ha).2)
    refine ⟨inflateWord (record3Word c) mult, ?_, fun a ha => ?_⟩
    · intro i
      exact mem_inflateWord_of_mem hlen hpos (isSpanningWord_record3Word c i)
    · simpa using hprod a ha
  have hF_cover : ∀ D : Finset (Fin r), HasCommonSpanningWord K D → ∃ c : Fin 3, D ⊆ F c := by
    intro D hD
    obtain ⟨first, last, mid, hlt, hf, hl, hspan, hne⟩ :=
      exists_oriented_minimal_spanning_word (by decide : 2 ≤ 3) hHerm hD
    obtain ⟨c, k, hk1, hword_eq⟩ := classify_oriented_word_h3 hlt hf hl hspan
    refine ⟨c, fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
    have ha_ne : (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) *
        matWordProd (K a) (inflateWord (record3Word c) [1, k, 1]) ≠ 0 := by
      rw [Matrix.one_mul, ← hword_eq]
      exact hne a ha
    have hlen_c : ([1, k, 1] : List ℕ).length = (record3Word c).length := by
      fin_cases c <;> rfl
    have hpos_c : ∀ n ∈ ([1, k, 1] : List ℕ), 1 ≤ n := by
      intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> omega
    exact exists_isSpecProjProd_of_inflateWord (hPSD a) (record3Word c) [1, k, 1] 1
      hlen_c hpos_c ha_ne
  have hcard : (maximalSpanningSubsets K).card ≤ 3 := by
    simpa using card_maximalSpanningSubsets_le_of_cover F hF_valid hF_cover
  exact ⟨hcard, fun hsyn => le_trans (le_card_maximalSpanningSubsets_of_minimalSynergy hsyn) hcard⟩

/-! ### Run-Length Compression and Exact Upper Bound `24` for Four Hypotheses (`h = 4`) -/

/-- No two adjacent elements of a list are equal. -/
def NoAdjEq {α : Type*} : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ NoAdjEq (b :: rest)

/-- Run-length compression of a list `L` into `(base, mult)` with `NoAdjEq base`,
    `mult.length = base.length`, `∀ n ∈ mult, 1 ≤ n`, and `L = inflateWord base mult`. -/
def runLengthCompress {α : Type*} [DecidableEq α] : List α → List α × List ℕ
  | [] => ([], [])
  | x :: rest =>
    match runLengthCompress rest with
    | ([], _) => ([x], [1])
    | (_ :: _, []) => ([x], [1])
    | (y :: ys, n :: ns) =>
      if x = y then (y :: ys, (n + 1) :: ns) else (x :: y :: ys, 1 :: n :: ns)

lemma runLengthCompress_spec {α : Type*} [DecidableEq α] (L : List α) :
    let bc := runLengthCompress L
    bc.2.length = bc.1.length ∧
    (∀ n ∈ bc.2, 1 ≤ n) ∧
    NoAdjEq bc.1 ∧
    (∀ {h : ℕ} (f : α → Fin h), L.map f = inflateWord (bc.1.map f) bc.2) ∧
    (∀ z : α, z ∈ bc.1 ↔ z ∈ L) := by
  induction L with
  | nil =>
    simp [runLengthCompress, inflateWord, NoAdjEq]
  | cons x rest ih =>
    dsimp only at ih ⊢
    rcases hrc : runLengthCompress rest with ⟨base, mult⟩
    rw [hrc] at ih
    rcases ih with ⟨hlen, hpos, hchain, hinf, hmem⟩
    cases base with
    | nil =>
      cases mult with
      | nil =>
        simp only [runLengthCompress, hrc]
        refine ⟨rfl, ?_, trivial, ?_, ?_⟩
        · intro n hn; simp only [List.mem_singleton] at hn; omega
        · intro h f; simp [inflateWord, hinf f]
        · intro z; simp [← hmem z]
      | cons _ _ => simp at hlen
    | cons y ys =>
      cases mult with
      | nil => simp at hlen
      | cons n ns =>
        by_cases hxy : x = y
        · subst hxy
          simp only [runLengthCompress, hrc, ↓reduceIte]
          refine ⟨by simpa using hlen, ?_, hchain, ?_, ?_⟩
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · exact hpos m (List.mem_cons_of_mem _ hm')
          · intro h f
            have h1 := hinf f
            simp only [List.map_cons, inflateWord] at h1 ⊢
            rw [h1, List.replicate_succ]
            rfl
          · intro z
            simp only [List.mem_cons]
            have hz := hmem z
            simp only [List.mem_cons] at hz
            tauto
        · simp only [runLengthCompress, hrc, hxy, ↓reduceIte]
          refine ⟨by simp [hlen], ?_, ⟨hxy, hchain⟩, ?_, ?_⟩
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · exact hpos m hm'
          · intro h f
            have h1 := hinf f
            simp only [List.map_cons, inflateWord] at h1 ⊢
            rw [h1]
            simp
          · intro z
            simp only [List.mem_cons, ← hmem z]

/-- The `6 × 2 × 2 = 24` record types for `h = 4`:
    6 unordered endpoint pairs `first < last`, 2 choices of initial inner label,
    and 2 parity choices (whether the final inner label equals the initial inner label). -/
abbrev Record4 := Fin 6 × Bool × Bool

lemma card_record4 : Fintype.card Record4 = 24 := by decide

def endpointPairs4 : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

def innerPairs4 : Fin 6 → Fin 4 × Fin 4
  | 0 => (2, 3)
  | 1 => (1, 3)
  | 2 => (1, 2)
  | 3 => (0, 3)
  | 4 => (0, 2)
  | 5 => (0, 1)

def record4Endpoints (c : Record4) : Fin 4 × Fin 4 :=
  endpointPairs4 c.1

def record4Inner (c : Record4) : Fin 4 × Fin 4 :=
  if c.2.1 then (innerPairs4 c.1).swap else innerPairs4 c.1

def record4EndTail (c : Record4) : List (Fin 4) :=
  if c.2.2 then [(record4Inner c).1, (record4Endpoints c).2] else [(record4Endpoints c).2]

/-- Canonical alternating reduced word of parameter `m : ℕ` for record `c : Record4`:
    `[first] ++ ([p, q])^{m+1} ++ ([p, last] or [last])`. -/
def record4Word (c : Record4) (m : ℕ) : List (Fin 4) :=
  [(record4Endpoints c).1] ++
    (List.replicate (m + 1) [(record4Inner c).1, (record4Inner c).2]).flatten ++
    record4EndTail c

lemma record4Word_cons_form (c : Record4) (m : ℕ) :
    record4Word c m =
      (record4Endpoints c).1 :: (record4Inner c).1 :: (record4Inner c).2 ::
        ((List.replicate m [(record4Inner c).1, (record4Inner c).2]).flatten ++
          record4EndTail c) := by
  simp [record4Word, List.replicate_succ]

lemma isSpanningWord_record4Word (c : Record4) (m : ℕ) :
    IsSpanningWord (record4Word c m) := by
  intro i
  rw [record4Word_cons_form]
  rcases c with ⟨ep, b1, b2⟩
  have h4 : i ∈ [(endpointPairs4 ep).1,
      (if b1 then (innerPairs4 ep).swap else innerPairs4 ep).1,
      (if b1 then (innerPairs4 ep).swap else innerPairs4 ep).2,
      (endpointPairs4 ep).2] := by
    fin_cases ep <;> cases b1 <;> fin_cases i <;> decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
  simp only [record4Endpoints, record4Inner, record4EndTail, List.mem_cons, List.mem_append]
  rcases h4 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · right; right; right; right
    cases b2 <;> simp

/-- Structural classification of any strictly alternating list on `{p, q}` starting
    with `p` of length `≥ 2`. -/
lemma alternating_two_colors_form (p q : Fin 4) :
    ∀ {L : List (Fin 4)},
      (∀ x ∈ L, x = p ∨ x = q) →
      NoAdjEq L →
      2 ≤ L.length →
      L.head? = some p →
      ∃ (m : ℕ) (sameEnd : Bool),
        L = (List.replicate (m + 1) [p, q]).flatten ++ (if sameEnd then [p] else []) := by
  have halt : ∀ (n : ℕ),
      ∀ {L : List (Fin 4)}, L.length = n →
      (∀ x ∈ L, x = p ∨ x = q) → NoAdjEq L →
      1 ≤ n → L.head? = some p →
      L = (List.replicate (n / 2) [p, q]).flatten ++ (if n % 2 = 1 then [p] else []) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro L hlen htwo hchain hn1 hhead
      cases L with
      | nil => simp at hlen; omega
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases rest with
        | nil =>
          simp at hlen
          subst hlen
          simp
        | cons b rest' =>
          rcases hchain with ⟨hab, hchain1⟩
          have hb_mem : b = a ∨ b = q := htwo b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hbq : b = q := hb_mem.resolve_left hab.symm
          subst hbq
          cases rest' with
          | nil =>
            simp at hlen
            subst hlen
            simp
          | cons c rest'' =>
            rcases hchain1 with ⟨hbc, hchain2⟩
            have hc_mem : c = a ∨ c = b :=
              htwo c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hca : c = a := hc_mem.resolve_right hbc.symm
            subst hca
            have hsub_len : (c :: rest'').length = n - 2 := by
              simp at hlen ⊢; omega
            have hn_ge3 : 3 ≤ n := by simp at hlen; omega
            have hsub := ih (n - 2) (by omega) hsub_len
              (fun x hx => htwo x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
              hchain2 (by omega) rfl
            have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
            have hmod : n % 2 = (n - 2) % 2 := by omega
            rw [hdiv, hmod, List.replicate_succ, List.flatten_cons]
            simpa [List.append_assoc] using congrArg (fun t => c :: b :: t) hsub
  intro L htwo hchain hk2 hhead
  have hform := halt L.length rfl htwo hchain (by omega) hhead
  refine ⟨L.length / 2 - 1, decide (L.length % 2 = 1), ?_⟩
  have hdiv : L.length / 2 - 1 + 1 = L.length / 2 := by omega
  rw [hdiv]
  simpa using hform

lemma classify_oriented_word_h4 {first last : Fin 4} {mid : List (Fin 4)}
    (hlt : first < last) (hf : first ∉ mid) (hl : last ∉ mid)
    (hspan : IsSpanningWord (first :: (mid ++ [last]))) :
    ∃ (c : Record4) (m : ℕ) (mult : List ℕ),
      mult.length = (record4Word c m).length ∧
      (∀ n ∈ mult, 1 ≤ n) ∧
      (first :: (mid ++ [last])) = inflateWord (record4Word c m) mult := by
  have ⟨ep, hep, htwo_ep, hneq_ab, ha_ne, hb_ne⟩ : ∃ ep : Fin 6,
      endpointPairs4 ep = (first, last) ∧
      (∀ x : Fin 4, x ≠ first → x ≠ last → x = (innerPairs4 ep).1 ∨ x = (innerPairs4 ep).2) ∧
      (innerPairs4 ep).1 ≠ (innerPairs4 ep).2 ∧
      ((innerPairs4 ep).1 ≠ first ∧ (innerPairs4 ep).1 ≠ last) ∧
      ((innerPairs4 ep).2 ≠ first ∧ (innerPairs4 ep).2 ≠ last) := by
    fin_cases first <;> fin_cases last
    all_goals try (exfalso; exact Nat.not_lt.mpr (by decide) (Fin.lt_def.mp hlt))
    · refine ⟨0, rfl, fun x h0 h1 => ?_, by decide, by decide, by decide⟩
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
    · refine ⟨1, rfl, fun x h0 h2 => ?_, by decide, by decide, by decide⟩
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
    · refine ⟨2, rfl, fun x h0 h3 => ?_, by decide, by decide, by decide⟩
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
    · refine ⟨3, rfl, fun x h1 h2 => ?_, by decide, by decide, by decide⟩
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
    · refine ⟨4, rfl, fun x h1 h3 => ?_, by decide, by decide, by decide⟩
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
    · refine ⟨5, rfl, fun x h2 h3 => ?_, by decide, by decide, by decide⟩
      fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  let bc := runLengthCompress mid
  have hspec := runLengthCompress_spec mid
  dsimp only at hspec
  rcases hspec with ⟨hlen_bc, hpos_bc, hchain_bc, hinf_bc, hmem_bc⟩
  have hlen_bc' : bc.2.length = bc.1.length := hlen_bc
  have hmid_inf : mid = inflateWord bc.1 bc.2 := by
    simpa using hinf_bc id
  let xA := (innerPairs4 ep).1
  let xB := (innerPairs4 ep).2
  have hxA_base : xA ∈ bc.1 := by
    rw [hmem_bc]
    have h := hspan xA
    rcases List.mem_cons.mp h with h1 | hrest
    · exact False.elim (ha_ne.1 h1)
    · rcases List.mem_append.mp hrest with h2 | h3
      · exact h2
      · simp only [List.mem_singleton] at h3
        exact False.elim (ha_ne.2 h3)
  have hxB_base : xB ∈ bc.1 := by
    rw [hmem_bc]
    have h := hspan xB
    rcases List.mem_cons.mp h with h1 | hrest
    · exact False.elim (hb_ne.1 h1)
    · rcases List.mem_append.mp hrest with h2 | h3
      · exact h2
      · simp only [List.mem_singleton] at h3
        exact False.elim (hb_ne.2 h3)
  have hlen_ge2 : 2 ≤ bc.1.length := by
    cases hbc : bc.1 with
    | nil => rw [hbc] at hxA_base; cases hxA_base
    | cons u tail =>
      cases tail with
      | nil =>
        rw [hbc] at hxA_base hxB_base
        simp only [List.mem_singleton] at hxA_base hxB_base
        exact False.elim (hneq_ab (hxA_base.trans hxB_base.symm))
      | cons v rest => simp
  have htwo_base : ∀ z ∈ bc.1, z = xA ∨ z = xB := by
    intro z hz
    rw [hmem_bc] at hz
    exact htwo_ep z (fun h => hf (h ▸ hz)) (fun h => hl (h ▸ hz))
  have happ : ∀ (L1 : List (Fin 4)) (M1 : List ℕ),
      M1.length = L1.length →
      inflateWord (L1 ++ [last]) (M1 ++ [1]) = inflateWord L1 M1 ++ [last] := by
    intro L1 M1 hL
    induction L1 generalizing M1 with
    | nil =>
      cases M1 with
      | nil => simp [inflateWord]
      | cons _ _ => simp at hL
    | cons a L1' ih =>
      cases M1 with
      | nil => simp at hL
      | cons k M1' =>
        simp [inflateWord, ih M1' (Nat.succ.inj hL), List.append_assoc]
  cases hbc_head : bc.1 with
  | nil => rw [hbc_head] at hlen_ge2; simp at hlen_ge2
  | cons u tail =>
    have hu : u = xA ∨ u = xB := htwo_base u (by rw [hbc_head]; exact List.mem_cons_self)
    have hhead_u : bc.1.head? = some u := by rw [hbc_head]; rfl
    rcases hu with huA | huB
    · rw [huA] at hhead_u
      obtain ⟨m, sameEnd, hform⟩ :=
        alternating_two_colors_form xA xB htwo_base hchain_bc hlen_ge2 hhead_u
      let c : Record4 := (ep, false, sameEnd)
      have hrec_eq : record4Word c m = first :: (bc.1 ++ [last]) := by
        dsimp [record4Word, c, record4Endpoints, record4Inner, record4EndTail, xA, xB] at hform ⊢
        rw [hep, hform]
        cases sameEnd <;> simp [List.append_assoc]
      refine ⟨c, m, [1] ++ bc.2 ++ [1], ?_, ?_, ?_⟩
      · rw [hrec_eq]; simp [hlen_bc']
      · intro n hn
        simp only [List.mem_append, List.mem_singleton] at hn
        rcases hn with (rfl | hn') | rfl
        · omega
        · exact hpos_bc n hn'
        · omega
      · rw [hrec_eq]
        change first :: (mid ++ [last]) = inflateWord (first :: (bc.1 ++ [last])) (1 :: (bc.2 ++ [1]))
        simp only [inflateWord, List.replicate_one, List.singleton_append]
        rw [happ bc.1 bc.2 hlen_bc', ← hmid_inf]
    · rw [huB] at hhead_u
      have htwo_swap : ∀ z ∈ bc.1, z = xB ∨ z = xA := fun z hz => (htwo_base z hz).symm
      obtain ⟨m, sameEnd, hform⟩ :=
        alternating_two_colors_form xB xA htwo_swap hchain_bc hlen_ge2 hhead_u
      let c : Record4 := (ep, true, sameEnd)
      have hrec_eq : record4Word c m = first :: (bc.1 ++ [last]) := by
        dsimp [record4Word, c, record4Endpoints, record4Inner, record4EndTail, xA, xB] at hform ⊢
        rw [hep, hform]
        cases sameEnd <;> simp [List.append_assoc]
      refine ⟨c, m, [1] ++ bc.2 ++ [1], ?_, ?_, ?_⟩
      · rw [hrec_eq]; simp [hlen_bc']
      · intro n hn
        simp only [List.mem_append, List.mem_singleton] at hn
        rcases hn with (rfl | hn') | rfl
        · omega
        · exact hpos_bc n hn'
        · omega
      · rw [hrec_eq]
        change first :: (mid ++ [last]) = inflateWord (first :: (bc.1 ++ [last])) (1 :: (bc.2 ++ [1]))
        simp only [inflateWord, List.replicate_one, List.singleton_append]
        rw [happ bc.1 bc.2 hlen_bc', ← hmid_inf]

/-- Prolongation of a 4-hypothesis record `c` from length parameter `m` to all `m + k` (`k ≥ N₀`). -/
lemma prolong_record4_specProjProd {d : ℕ} {M : Experiment 4 d} (hM : ∀ i, IsPSD (M i))
    (c : Record4) {m : ℕ} {W_mat : Matrix (Fin d) (Fin d) ℂ}
    (hspec : IsSpecProjProd M hM (record4Word c m) W_mat) (hne : W_mat ≠ 0) :
    ∃ N₀ : ℕ, ∀ k ≥ N₀, ∃ W_ext,
      IsSpecProjProd M hM (record4Word c (k + m)) W_ext ∧ 1 * W_ext ≠ 0 := by
  rw [record4Word_cons_form] at hspec
  cases hspec with
  | cons μ_f hμ_f h1 =>
    cases h1 with
    | cons μ_p hμ_p h2 =>
      cases h2 with
      | cons μ_q hμ_q htail =>
        rename_i V_tail
        let Ef := specProj (hM (record4Endpoints c).1).1 μ_f
        let P := specProj (hM (record4Inner c).1).1 μ_p
        let Q := specProj (hM (record4Inner c).2).1 μ_q
        have h_ne4 : Ef * P * Q * V_tail ≠ 0 := by
          simpa [Ef, P, Q, Matrix.mul_assoc] using hne
        obtain ⟨_, N₀, hN₀⟩ := alternating_proj_prolongation Ef P Q V_tail
          (isHermitian_specProj _ _) (specProj_mul_self _ _)
          (isHermitian_specProj _ _) (specProj_mul_self _ _) h_ne4
        refine ⟨N₀, fun k hk => ?_⟩
        have hrep := isSpecProjProd_replicate_pair hμ_p hμ_q htail (k + 1)
        have hword_km : record4Word c (k + m) =
            (record4Endpoints c).1 ::
              ((List.replicate (k + 1) [(record4Inner c).1, (record4Inner c).2]).flatten ++
                ((List.replicate m [(record4Inner c).1, (record4Inner c).2]).flatten ++
                  record4EndTail c)) := by
          unfold record4Word
          rw [show k + m + 1 = (k + 1) + m by omega, List.replicate_add, List.flatten_append]
          simp [List.append_assoc]
        rw [hword_km]
        refine ⟨Ef * ((P * Q) ^ (k + 1) * V_tail), IsSpecProjProd.cons μ_f hμ_f hrep, ?_⟩
        rw [Matrix.one_mul, ← Matrix.mul_assoc]
        exact hN₀ k hk

/-- **`h = 4` Exact Maximal Synergy Bound (`≤ 24`)**:
    For any finite-dimensional family of `r` valid 4-hypothesis catalysts `K^1, ..., K^r`,
    the number of maximal subsets supporting a common spanning word is at most `24`,
    and any minimal `r`-way synergy ensemble satisfies `r ≤ 24`. -/
theorem h4_maximal_spanning_subsets_card_le_twentyfour {r : ℕ} {d : Fin r → ℕ}
    (K : (a : Fin r) → Experiment 4 (d a))
    (hValid : ∀ a : Fin r, IsValidExperiment (K a)) :
    (maximalSpanningSubsets K).card ≤ 24 ∧
    (IsMinimalAllWaySynergy K → r ≤ 24) := by
  classical
  have hPSD : ∀ a : Fin r, ∀ i : Fin 4, IsPSD (K a i) := fun a i => (hValid a i).1
  have hHerm : ∀ a ∈ (Finset.univ : Finset (Fin r)), ∀ i : Fin 4, (K a i).IsHermitian :=
    fun a _ i => (hPSD a i).1
  let F : Record4 → Finset (Fin r) := fun c =>
    Finset.univ.filter (fun a =>
      ∃ (m : ℕ) (V : Matrix (Fin (d a)) (Fin (d a)) ℂ),
        IsSpecProjProd (K a) (hPSD a) (record4Word c m) V ∧ V ≠ 0)
  have hF_valid : ∀ c : Record4, HasCommonSpanningWord K (F c) := by
    intro c
    have hprolong : ∀ a : Fin r, ∃ (m_a N_a : ℕ),
        a ∈ F c → ∀ k ≥ N_a, ∃ W_ext,
          IsSpecProjProd (K a) (hPSD a) (record4Word c (k + m_a)) W_ext ∧ 1 * W_ext ≠ 0 := by
      intro a
      by_cases ha : a ∈ F c
      · rcases (Finset.mem_filter.mp ha).2 with ⟨m_a, V_a, hspec_a, hne_a⟩
        obtain ⟨N_a, hN_a⟩ := prolong_record4_specProjProd (hPSD a) c hspec_a hne_a
        exact ⟨m_a, N_a, fun _ => hN_a⟩
      · exact ⟨0, 0, fun h => False.elim (ha h)⟩
    choose mf Nf hpro using hprolong
    let boundFun : Fin r → ℕ := fun a => Nf a + mf a
    let M_common : ℕ := (F c).sup boundFun
    have hall_common : ∀ a ∈ F c, ∃ W_ext,
        IsSpecProjProd (K a) (hPSD a) (record4Word c M_common) W_ext ∧ 1 * W_ext ≠ 0 := by
      intro a ha
      have hle : boundFun a ≤ M_common := Finset.le_sup (f := boundFun) ha
      dsimp [boundFun] at hle
      let k_a := M_common - mf a
      have hk_ge : Nf a ≤ k_a := by omega
      have hkm : k_a + mf a = M_common := by omega
      rw [← hkm]
      exact hpro a ha k_a hk_ge
    obtain ⟨mult, hlen, hpos, hprod⟩ := exists_common_mult_of_isSpecProjProd K hPSD (F c)
      (record4Word c M_common) (fun _ => 1) hall_common
    refine ⟨inflateWord (record4Word c M_common) mult, ?_, fun a ha => ?_⟩
    · intro i
      exact mem_inflateWord_of_mem hlen hpos (isSpanningWord_record4Word c M_common i)
    · simpa using hprod a ha
  have hF_cover : ∀ D : Finset (Fin r), HasCommonSpanningWord K D → ∃ c : Record4, D ⊆ F c := by
    intro D hD
    obtain ⟨first, last, mid, hlt, hf, hl, hspan, hne⟩ :=
      exists_oriented_minimal_spanning_word (by decide : 2 ≤ 4) hHerm hD
    obtain ⟨c, m, mult, hlen_m, hpos_m, hword_eq⟩ := classify_oriented_word_h4 hlt hf hl hspan
    refine ⟨c, fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
    have ha_ne : (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) *
        matWordProd (K a) (inflateWord (record4Word c m) mult) ≠ 0 := by
      rw [Matrix.one_mul, ← hword_eq]
      exact hne a ha
    obtain ⟨V, hV, h1V⟩ := exists_isSpecProjProd_of_inflateWord (hPSD a)
      (record4Word c m) mult 1 hlen_m hpos_m ha_ne
    exact ⟨m, V, hV, by simpa using h1V⟩
  have hcard : (maximalSpanningSubsets K).card ≤ 24 := by
    have hle := card_maximalSpanningSubsets_le_of_cover F hF_valid hF_cover
    rwa [card_record4] at hle
  exact ⟨hcard, fun hsyn => le_trans (le_card_maximalSpanningSubsets_of_minimalSynergy hsyn) hcard⟩

/-! ## 5. Complete Realization of Arbitrary Downward-Closed Families for `h ≥ 5` (`∞`) -/

/-! ### Invertible Gram Square-Root Factorization and Chain Non-Vanishing Engine -/

/-- Spectral square-root factor `R = diag(√λ_k) Uᴴ` of a PSD matrix `G`, satisfying `Rᴴ R = G`. -/
def psdSqrtFactor {L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPSD G) :
    Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal (fun k => (Real.sqrt (hG.1.eigenvalues k) : ℂ)) *
    (hG.1.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℂ)ᴴ

lemma psdSqrtFactor_conjTranspose_mul {L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPSD G) :
    (psdSqrtFactor hG)ᴴ * psdSqrtFactor hG = G := by
  let U : Matrix (Fin L) (Fin L) ℂ := hG.1.eigenvectorUnitary
  let D : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.diagonal (fun k => (Real.sqrt (hG.1.eigenvalues k) : ℂ))
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, conjTranspose_apply]
    · simp [D, conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  calc (psdSqrtFactor hG)ᴴ * psdSqrtFactor hG
      = (U * Dᴴ) * (D * Uᴴ) := by
          simp [psdSqrtFactor, U, D, conjTranspose_mul]
    _ = U * (D * D) * Uᴴ := by
          rw [hD_herm]
          simp [Matrix.mul_assoc]
    _ = G := by
          rw [Matrix.diagonal_mul_diagonal]
          have hsq : (fun k : Fin L =>
              (Real.sqrt (hG.1.eigenvalues k) : ℂ) * (Real.sqrt (hG.1.eigenvalues k) : ℂ)) =
              (fun k : Fin L => ((hG.1.eigenvalues k : ℝ) : ℂ)) := by
            ext k
            norm_cast
            exact Real.mul_self_sqrt (eigenvalues_nonneg_of_isPSD hG k)
          rw [hsq]
          exact spectral_decomp_eq hG.1

lemma trace_psdSqrtFactor_sandwich {L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPSD G)
    (X : Matrix (Fin L) (Fin L) ℂ) :
    Matrix.trace (psdSqrtFactor hG * X * (psdSqrtFactor hG)ᴴ) = Matrix.trace (X * G) := by
  rw [Matrix.trace_mul_cycle (psdSqrtFactor hG) X (psdSqrtFactor hG)ᴴ,
    psdSqrtFactor_conjTranspose_mul hG, Matrix.trace_mul_comm]

/-- Nonnegativity of `Re Tr(A B)` for any two PSD operators `A, B`. -/
lemma trace_mul_re_nonneg_of_isPSD {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) :
    0 ≤ (Matrix.trace (A * B)).re := by
  let R := psdSqrtFactor hA
  have hfac : Rᴴ * R = A := psdSqrtFactor_conjTranspose_mul hA
  have htr : Matrix.trace (A * B) = Matrix.trace (R * B * Rᴴ) := by
    calc Matrix.trace (A * B)
        = Matrix.trace ((Rᴴ * R) * B) := by rw [hfac]
      _ = Matrix.trace (Rᴴ * (R * B)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((R * B) * Rᴴ) := Matrix.trace_mul_comm Rᴴ (R * B)
  rw [htr]
  exact (hB.conj R).trace_re_nonneg

/-- Inverse of `psdSqrtFactor` when `G` is strictly positive definite (`IsPD G`). -/
def pdSqrtInv {L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPD G) :
    Matrix (Fin L) (Fin L) ℂ :=
  (hG.1.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℂ) *
    Matrix.diagonal (fun k => (((Real.sqrt (hG.1.eigenvalues k))⁻¹ : ℝ) : ℂ))

lemma pdSqrtInv_mul_psdSqrtFactor {L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPD G) :
    pdSqrtInv hG * psdSqrtFactor hG.isPSD = 1 := by
  let U : Matrix (Fin L) (Fin L) ℂ := hG.1.eigenvectorUnitary
  let D₁ : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.diagonal (fun k => (((Real.sqrt (hG.1.eigenvalues k))⁻¹ : ℝ) : ℂ))
  let D₂ : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.diagonal (fun k => (Real.sqrt (hG.1.eigenvalues k) : ℂ))
  calc pdSqrtInv hG * psdSqrtFactor hG.isPSD
      = (U * D₁) * (D₂ * Uᴴ) := rfl
    _ = U * (D₁ * D₂) * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * 1 * Uᴴ := by
        congr 2
        dsimp [D₁, D₂]
        rw [Matrix.diagonal_mul_diagonal]
        have h1 : (fun k : Fin L =>
            (((Real.sqrt (hG.1.eigenvalues k))⁻¹ : ℝ) : ℂ) *
              (Real.sqrt (hG.1.eigenvalues k) : ℂ)) = fun _ => (1 : ℂ) := by
          ext k
          have hpos : 0 < Real.sqrt (hG.1.eigenvalues k) :=
            Real.sqrt_pos.mpr (eigenvalues_pos_of_isPD hG k)
          norm_cast
          exact inv_mul_cancel₀ (ne_of_gt hpos)
        rw [h1, diagonal_one]
    _ = 1 := by
        rw [Matrix.mul_one]
        exact eigenvectorUnitary_mul_conjTranspose hG.1

lemma pdSqrt_sandwich_ne_zero_iff {L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPD G)
    (X : Matrix (Fin L) (Fin L) ℂ) :
    psdSqrtFactor hG.isPSD * X * (psdSqrtFactor hG.isPSD)ᴴ ≠ 0 ↔ X ≠ 0 := by
  let R := psdSqrtFactor hG.isPSD
  let Rinv := pdSqrtInv hG
  have hL : Rinv * R = 1 := pdSqrtInv_mul_psdSqrtFactor hG
  have hR : Rᴴ * Rinvᴴ = 1 := by
    have h := congrArg conjTranspose hL
    simpa [conjTranspose_mul] using h
  constructor
  · intro hne hX
    apply hne
    simp [hX]
  · intro hX h0
    apply hX
    calc X = (Rinv * R) * X * (Rᴴ * Rinvᴴ) := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
      _ = Rinv * (R * X * Rᴴ) * Rinvᴴ := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp

/-- Alternating chain product `P_{w_0} G P_{w_1} G ⋯ G P_{w_m}` for Gram-constructed experiments. -/
def gramChainProd {h L : ℕ} (G : Matrix (Fin L) (Fin L) ℂ)
    (P : Fin h → Matrix (Fin L) (Fin L) ℂ) : List (Fin h) → Matrix (Fin L) (Fin L) ℂ
  | [] => 1
  | [i] => P i
  | i :: j :: rest => P i * G * gramChainProd G P (j :: rest)

/-- General Gram-factorized experiment `M_i = c_i • (R * P_i * Rᴴ)`. -/
def gramFactorExp {h L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPD G)
    (P : Fin h → Matrix (Fin L) (Fin L) ℂ) (c : Fin h → ℝ) : Experiment h L :=
  let R := psdSqrtFactor hG.isPSD
  fun i => (c i : ℂ) • (R * P i * Rᴴ)

lemma matWordProd_gramFactorExp_nonempty {h L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPD G)
    (P : Fin h → Matrix (Fin L) (Fin L) ℂ) (c : Fin h → ℝ) :
    ∀ {w : List (Fin h)}, w ≠ [] →
      matWordProd (gramFactorExp hG P c) w =
        ((w.map (fun i => (c i : ℂ))).prod) •
          (psdSqrtFactor hG.isPSD * gramChainProd G P w * (psdSqrtFactor hG.isPSD)ᴴ)
  | [], hne => False.elim (hne rfl)
  | [i], _ => by
    simp [gramFactorExp, gramChainProd]
  | i :: j :: rest, _ => by
    have ih := matWordProd_gramFactorExp_nonempty hG P c (List.cons_ne_nil j rest)
    let R := psdSqrtFactor hG.isPSD
    have hRR : Rᴴ * R = G := psdSqrtFactor_conjTranspose_mul hG.isPSD
    rw [matWordProd_cons, ih]
    simp only [gramFactorExp, List.map_cons, List.prod_cons, gramChainProd]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    calc (R * P i * Rᴴ) * (R * gramChainProd G P (j :: rest) * Rᴴ)
        = R * (P i * (Rᴴ * R) * gramChainProd G P (j :: rest)) * Rᴴ := by
            simp [Matrix.mul_assoc]
      _ = R * (P i * G * gramChainProd G P (j :: rest)) * Rᴴ := by
            rw [hRR]

lemma matWordProd_gramFactorExp_ne_zero_iff {h L : ℕ} {G : Matrix (Fin L) (Fin L) ℂ} (hG : IsPD G)
    (P : Fin h → Matrix (Fin L) (Fin L) ℂ) {c : Fin h → ℝ} (hc : ∀ i, 0 < c i)
    {w : List (Fin h)} (hw : w ≠ []) :
    matWordProd (gramFactorExp hG P c) w ≠ 0 ↔ gramChainProd G P w ≠ 0 := by
  rw [matWordProd_gramFactorExp_nonempty hG P c hw]
  have hprod_ne : (w.map (fun i => (c i : ℂ))).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro hz
    rcases List.mem_map.mp hz with ⟨i, _, hi0⟩
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hc i)) hi0
  rw [smul_ne_zero_iff, and_iff_right hprod_ne]
  exact pdSqrt_sandwich_ne_zero_iff hG _

/-! ### Tridiagonal Path Gram Matrix `G = I + (1/4) A_path` and Lazy Walk Equivalence -/

/-- Real tridiagonal path Gram matrix `G = I + (1/4) A_path` on `Fin L`. -/
def pathGramReal (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun p q =>
    if p = q then 1
    else if p.val + 1 = q.val ∨ q.val + 1 = p.val then (1 / 4 : ℝ)
    else 0

lemma pathGramReal_symm (L : ℕ) (p q : Fin L) :
    pathGramReal L p q = pathGramReal L q p := by
  simp only [pathGramReal, Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hqp : ¬(q = p) := Ne.symm hpq
    simp only [hpq, hqp, ↓reduceIte]
    by_cases hadj : p.val + 1 = q.val ∨ q.val + 1 = p.val
    · have hadj' : q.val + 1 = p.val ∨ p.val + 1 = q.val := hadj.symm
      simp [hadj, hadj']
    · have hadj' : ¬(q.val + 1 = p.val ∨ p.val + 1 = q.val) := fun h => hadj h.symm
      simp [hadj, hadj']

lemma pathGramReal_nonneg (L : ℕ) (p q : Fin L) :
    0 ≤ pathGramReal L p q := by
  simp only [pathGramReal, Matrix.of_apply]
  split_ifs <;> norm_num

lemma pathGramReal_pos_iff (L : ℕ) (p q : Fin L) :
    0 < pathGramReal L p q ↔ (p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1) := by
  simp only [pathGramReal, Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hval_ne : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    simp only [hpq, ↓reduceIte]
    by_cases hadj : p.val + 1 = q.val ∨ q.val + 1 = p.val
    · simp only [hadj, ↓reduceIte]
      constructor
      · intro _; omega
      · intro _; norm_num
    · simp only [hadj, ↓reduceIte, lt_self_iff_false, false_iff]
      omega

lemma pathGramReal_offdiag_sum_le_half (L : ℕ) (p : Fin L) :
    ∑ q ∈ Finset.univ.erase p, |pathGramReal L p q| ≤ (1 / 2 : ℝ) := by
  classical
  let N_adj : Finset (Fin L) :=
    (Finset.univ.erase p).filter (fun q => p.val + 1 = q.val ∨ q.val + 1 = p.val)
  have hsum : ∑ q ∈ Finset.univ.erase p, |pathGramReal L p q| =
      ∑ _q ∈ N_adj, (1 / 4 : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase p)
      (fun q => p.val + 1 = q.val ∨ q.val + 1 = p.val)]
    have hzero : ∑ x ∈ (Finset.univ.erase p).filter
        (fun q => ¬(p.val + 1 = q.val ∨ q.val + 1 = p.val)), |pathGramReal L p x| = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hne : p ≠ q := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1.symm
      have hnot := (Finset.mem_filter.mp hq).2
      simp [pathGramReal, hne, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hne : p ≠ q := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1.symm
    have hadj := (Finset.mem_filter.mp hq).2
    simp [pathGramReal, hne, hadj]
  rw [hsum]
  have hcard : N_adj.card ≤ 2 := by
    by_cases hL : L = 0
    · subst hL; exact Fin.elim0 p
    · let f : Bool → Fin L := fun b =>
        if b then
          if h1 : p.val + 1 < L then ⟨p.val + 1, h1⟩ else p
        else
          if h2 : 1 ≤ p.val then ⟨p.val - 1, by omega⟩ else p
      have hsub : N_adj ⊆ Finset.univ.image f := by
        intro q hq
        have hadj := (Finset.mem_filter.mp hq).2
        rw [Finset.mem_image]
        rcases hadj with h1 | h2
        · refine ⟨true, Finset.mem_univ _, ?_⟩
          simp [f, h1]
        · refine ⟨false, Finset.mem_univ _, ?_⟩
          have hge : 1 ≤ p.val := by omega
          simp [f, hge, Fin.ext_iff]
          omega
      calc N_adj.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset Bool).card := Finset.card_image_le
        _ = 2 := by decide
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard_r : (N_adj.card : ℝ) ≤ 2 := Nat.cast_le.mpr hcard
  linarith

/-- Strict positive definiteness of the tridiagonal path Gram matrix `I + (1/4) A_path`. -/
theorem isPD_pathGram (L : ℕ) :
    IsPD ((pathGramReal L).map Complex.ofReal) := by
  let B := pathGramReal L
  have hHerm : (B.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, Matrix.map_apply, RCLike.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (pathGramReal_symm L j i)
  refine ⟨hHerm, fun v hv => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hre : (vecQuad (B.map Complex.ofReal) v).re =
      ∑ i : Fin L, ∑ j : Fin L, B i j * ((star (v i)) * v j).re := by
    simp only [vecQuad, mulVec, dotProduct, Matrix.map_apply, Pi.star_apply,
      Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : star (v i) * ((B i j : ℂ) * v j) = (B i j : ℂ) * (star (v i) * v j) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  have hpair : ∀ i j : Fin L,
      -|B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2 ≤
        B i j * ((star (v i)) * v j).re := by
    intro i j
    have hprod : 2 * |((star (v i)) * v j).re| ≤
        Complex.normSq (v i) + Complex.normSq (v j) := by
      simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]
      rcases abs_cases ((v i).re * (v j).re - -(v i).im * (v j).im) with ⟨_, _⟩ | ⟨_, _⟩
      · nlinarith [sq_nonneg ((v i).re - (v j).re), sq_nonneg ((v i).im - (v j).im)]
      · nlinarith [sq_nonneg ((v i).re + (v j).re), sq_nonneg ((v i).im + (v j).im)]
    have hcs : 2 * |B i j * ((star (v i)) * v j).re| ≤
        |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) := by
      rw [abs_mul]
      nlinarith [abs_nonneg (B i j)]
    have hneg := neg_abs_le (B i j * ((star (v i)) * v j).re)
    linarith
  have hrow : ∀ i : Fin L,
      Complex.normSq (v i) -
        (∑ j ∈ Finset.univ.erase i, |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2) ≤
      ∑ j : Fin L, B i j * ((star (v i)) * v j).re := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hdiag : B i i * ((star (v i)) * v i).re = Complex.normSq (v i) := by
      have hBii : B i i = 1 := by simp [B, pathGramReal]
      rw [hBii, one_mul, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hdiag]
    have hoff : -(∑ j ∈ Finset.univ.erase i,
        |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2) ≤
        ∑ j ∈ Finset.univ.erase i, B i j * ((star (v i)) * v j).re := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      linarith [hpair i j]
    linarith
  have htot_ge : (1 / 2 : ℝ) * (∑ i : Fin L, Complex.normSq (v i)) ≤
      ∑ i : Fin L, ∑ j : Fin L, B i j * ((star (v i)) * v j).re := by
    have h1 : ∑ i : Fin L,
        (Complex.normSq (v i) -
          ∑ j ∈ Finset.univ.erase i, |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2) ≤
        ∑ i : Fin L, ∑ j : Fin L, B i j * ((star (v i)) * v j).re :=
      Finset.sum_le_sum fun i _ => hrow i
    have hsym_sum : (∑ i : Fin L, ∑ j ∈ Finset.univ.erase i,
        |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2) =
        ∑ i : Fin L, (∑ j ∈ Finset.univ.erase i, |B i j|) * Complex.normSq (v i) := by
      have hadd_zero : ∀ i : Fin L,
          (∑ j ∈ Finset.univ.erase i, |B i j| * (Complex.normSq (v i) + Complex.normSq (v j)) / 2) =
          (∑ j : Fin L, (if j = i then 0 else |B i j|) *
            (Complex.normSq (v i) + Complex.normSq (v j)) / 2) := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_mul, zero_div, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hji]
      simp_rw [hadd_zero]
      have hsplit : (∑ i : Fin L, ∑ j : Fin L,
          (if j = i then 0 else |B i j|) * (Complex.normSq (v i) + Complex.normSq (v j)) / 2) =
          (∑ i : Fin L, ∑ j : Fin L, (if j = i then 0 else |B i j|) * Complex.normSq (v i) / 2) +
          (∑ i : Fin L, ∑ j : Fin L, (if j = i then 0 else |B i j|) * Complex.normSq (v j) / 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have hswap : (∑ i : Fin L, ∑ j : Fin L,
          (if j = i then 0 else |B i j|) * Complex.normSq (v j) / 2) =
          (∑ i : Fin L, ∑ j : Fin L,
          (if j = i then 0 else |B i j|) * Complex.normSq (v i) / 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : j = i
        · subst hij; simp
        · have hji : i ≠ j := Ne.symm hij
          have hsym_ij : B i j = B j i := pathGramReal_symm L i j
          simp only [hij, hji, ↓reduceIte, hsym_ij]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_mul, zero_div, zero_add]
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [hji, ↓reduceIte]
      ring
    have hbound : ∑ i : Fin L, (∑ j ∈ Finset.univ.erase i, |B i j|) * Complex.normSq (v i) ≤
        (1 / 2 : ℝ) * ∑ i : Fin L, Complex.normSq (v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (pathGramReal_offdiag_sum_le_half L i)
        (Complex.normSq_nonneg (v i))
    rw [Finset.sum_sub_distrib, hsym_sum] at h1
    linarith
  have hsum_pos : 0 < ∑ i : Fin L, Complex.normSq (v i) :=
    Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  linarith

/-- Lazy path adjacency on `Fin L`: consecutive positions differ by at most `1`. -/
def IsLazyAdj {L : ℕ} : List (Fin L) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => (p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1) ∧ IsLazyAdj (q :: rest)

/-- Diagonal projector onto vertices of color `i` for a path coloring `color : Fin L → Fin h`. -/
def colorDiagProj {h L : ℕ} (color : Fin L → Fin h) (i : Fin h) :
    Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal (fun p => if color p = i then 1 else 0)

/-- Number of vertices of color `i` along `color : Fin L → Fin h`. -/
def colorCount {h L : ℕ} (color : Fin L → Fin h) (i : Fin h) : ℕ :=
  (Finset.univ.filter (fun p : Fin L => color p = i)).card

/-- Normalized density-matrix experiment constructed from a path coloring `color : Fin L → Fin h`
    with tridiagonal Gram matrix `I + (1/4) A_path`. -/
def pathColorExp {h L : ℕ} (color : Fin L → Fin h) : Experiment h L :=
  gramFactorExp (isPD_pathGram L) (colorDiagProj color)
    (fun i => (1 : ℝ) / (colorCount color i : ℝ))

lemma isValidExperiment_pathColorExp {h L : ℕ} (color : Fin L → Fin h)
    (hsurj : ∀ i : Fin h, ∃ p : Fin L, color p = i) :
    IsValidExperiment (pathColorExp color) := by
  intro i
  obtain ⟨p₀, hp₀⟩ := hsurj i
  have hcnt_pos : 0 < colorCount color i :=
    Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩⟩
  have hcnt_r : (0 : ℝ) < (colorCount color i : ℝ) := Nat.cast_pos.mpr hcnt_pos
  have hP_psd : IsPSD (colorDiagProj color i) := by
    refine ⟨?_, fun v => ?_⟩
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [colorDiagProj, conjTranspose_apply]
      · simp [colorDiagProj, conjTranspose_apply, Matrix.diagonal_apply_ne _ hab,
          Matrix.diagonal_apply_ne _ (Ne.symm hab)]
    · simp only [colorDiagProj, vecQuad, mulVec, dotProduct, Matrix.diagonal_apply,
        Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_nonneg fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · by_cases hc : color p = i
        · simp only [↓reduceIte, hc, one_mul]
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_nonneg (v p)
        · simp [hc]
      · intro q _ hqp; simp [hqp.symm]
      · intro h; exact False.elim (h (Finset.mem_univ p))
  let R := psdSqrtFactor (isPD_pathGram L).isPSD
  refine ⟨(hP_psd.conj R).smul_real (le_of_lt (one_div_pos.mpr hcnt_r)), ?_⟩
  change Matrix.trace (((1 / (colorCount color i : ℝ) : ℝ) : ℂ) • (R * colorDiagProj color i * Rᴴ)) = 1
  rw [Matrix.trace_smul, smul_eq_mul]
  have htr : Matrix.trace (R * colorDiagProj color i * Rᴴ) = (colorCount color i : ℂ) := by
    dsimp only [R]
    rw [trace_psdSqrtFactor_sandwich (isPD_pathGram L).isPSD (colorDiagProj color i)]
    simp only [Matrix.trace, Matrix.diag, colorDiagProj, Matrix.diagonal_mul, Matrix.map_apply]
    have hdiag : ∀ p : Fin L,
        (if color p = i then (1 : ℂ) else 0) * ((pathGramReal L p p : ℝ) : ℂ) =
        if color p = i then 1 else 0 := by
      intro p
      have hpp : pathGramReal L p p = 1 := by simp [pathGramReal]
      simp [hpp]
    simp_rw [hdiag, ← Finset.sum_filter]
    simp [colorCount]
  rw [htr]
  have hneC : (colorCount color i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcnt_pos)
  push_cast
  exact one_div_mul_cancel hneC

/-- Entrywise characterization of `gramChainProd` on `pathGramReal`: entries are real nonnegative,
    and `(p_start, p_end)` is strictly positive iff there exists a lazy walk from `p_start` to
    `p_end` colored by `w`. -/
lemma path_gramChainProd_entry_spec {h L : ℕ} (color : Fin L → Fin h) :
    ∀ {w : List (Fin h)}, w ≠ [] →
      ∀ (p_s p_e : Fin L),
        let C := gramChainProd ((pathGramReal L).map Complex.ofReal) (colorDiagProj color) w
        (C p_s p_e).im = 0 ∧
        0 ≤ (C p_s p_e).re ∧
        (0 < (C p_s p_e).re ↔
          ∃ ps : List (Fin L),
            ps.head? = some p_s ∧ ps.getLast? = some p_e ∧
            ps.map color = w ∧ IsLazyAdj ps)
  | [], hne, _, _ => False.elim (hne rfl)
  | [i], _, p_s, p_e => by
    dsimp only [gramChainProd, colorDiagProj]
    by_cases hpe : p_s = p_e
    · subst hpe
      by_cases hc : color p_s = i
      · simp only [diagonal_apply_eq, hc, ↓reduceIte, Complex.one_im, Complex.one_re,
          zero_le_one, zero_lt_one, true_and, true_iff]
        exact ⟨[p_s], rfl, rfl, by simp [hc], trivial⟩
      · simp only [diagonal_apply_eq, hc, ↓reduceIte, Complex.zero_im, Complex.zero_re,
          le_refl, lt_self_iff_false, true_and, false_iff]
        rintro ⟨ps, hhead, _, hmap, _⟩
        cases ps with
        | nil => simp at hhead
        | cons q qs =>
          cases qs with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap
            exact hc hmap.1
          | cons _ _ => simp at hmap
    · simp only [Matrix.diagonal_apply_ne _ hpe, Complex.zero_im, Complex.zero_re,
        le_refl, lt_self_iff_false, true_and, false_iff]
      rintro ⟨ps, hhead, hlast, hmap, _⟩
      cases ps with
      | nil => simp at hhead
      | cons q qs =>
        cases qs with
        | nil =>
          simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
          exact hpe (hhead.symm.trans hlast)
        | cons _ _ => simp at hmap
  | i :: j :: rest, _, p_s, p_e => by
    let G := (pathGramReal L).map Complex.ofReal
    let P_proj := colorDiagProj color
    let R := gramChainProd G P_proj (j :: rest)
    have ih := fun q => path_gramChainProd_entry_spec color (List.cons_ne_nil j rest) q p_e
    have hentry : (gramChainProd G P_proj (i :: j :: rest)) p_s p_e =
        if color p_s = i then ∑ q : Fin L, ((pathGramReal L p_s q : ℝ) : ℂ) * R q p_e else 0 := by
      change ((P_proj i * G) * R) p_s p_e = _
      simp only [Matrix.mul_apply, P_proj, colorDiagProj, Matrix.diagonal_apply, G, Matrix.map_apply]
      by_cases hc : color p_s = i
      · simp only [hc, ↓reduceIte]
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        rw [Finset.sum_eq_single p_s]
        · simp
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact False.elim (h (Finset.mem_univ p_s))
      · simp only [hc, ↓reduceIte]
        refine Finset.sum_eq_zero fun q _ => by simp
    dsimp only
    change ((gramChainProd G P_proj (i :: j :: rest)) p_s p_e).im = 0 ∧
      0 ≤ ((gramChainProd G P_proj (i :: j :: rest)) p_s p_e).re ∧
      (0 < ((gramChainProd G P_proj (i :: j :: rest)) p_s p_e).re ↔ _)
    rw [hentry]
    by_cases hc : color p_s = i
    · simp only [hc, ↓reduceIte, Complex.im_sum, Complex.re_sum]
      have him_term : ∀ q : Fin L, (((pathGramReal L p_s q : ℝ) : ℂ) * R q p_e).im = 0 := by
        intro q
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, (ih q).1, mul_zero, zero_mul, add_zero]
      have hre_term : ∀ q : Fin L,
          (((pathGramReal L p_s q : ℝ) : ℂ) * R q p_e).re =
            pathGramReal L p_s q * (R q p_e).re := by
        intro q
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp_rw [hre_term]
      have hterm_nn : ∀ q : Fin L, 0 ≤ pathGramReal L p_s q * (R q p_e).re :=
        fun q => mul_nonneg (pathGramReal_nonneg L p_s q) (ih q).2.1
      refine ⟨Finset.sum_eq_zero (fun q _ => him_term q),
        Finset.sum_nonneg (fun q _ => hterm_nn q), ?_⟩
      constructor
      · intro hsum_pos
        have ⟨q, _, hq_pos⟩ : ∃ q ∈ (Finset.univ : Finset (Fin L)),
            0 < pathGramReal L p_s q * (R q p_e).re := by
          by_contra hall
          push Not at hall
          have h0 : ∑ q : Fin L, pathGramReal L p_s q * (R q p_e).re = 0 :=
            Finset.sum_eq_zero fun q hq => le_antisymm (hall q hq) (hterm_nn q)
          linarith
        have hG_pos : 0 < pathGramReal L p_s q := by
          by_contra hle; push Not at hle
          have h0 : pathGramReal L p_s q = 0 := le_antisymm hle (pathGramReal_nonneg L p_s q)
          rw [h0, zero_mul] at hq_pos; exact lt_irrefl 0 hq_pos
        have hR_pos : 0 < (R q p_e).re :=
          pos_of_mul_pos_right hq_pos (pathGramReal_nonneg L p_s q)
        have hadj := (pathGramReal_pos_iff L p_s q).mp hG_pos
        obtain ⟨qs, hqs_head, hqs_last, hqs_map, hqs_adj⟩ := (ih q).2.2.mp hR_pos
        cases qs with
        | nil => simp at hqs_head
        | cons q' qs' =>
          simp only [List.head?_cons, Option.some.injEq] at hqs_head
          subst hqs_head
          refine ⟨p_s :: q' :: qs', rfl, ?_, ?_, ⟨hadj, hqs_adj⟩⟩
          · simpa using hqs_last
          · simp [hc, hqs_map]
      · rintro ⟨ps, hhead, hlast, hmap, hadj⟩
        cases ps with
        | nil => simp at hhead
        | cons p' ps' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases ps' with
          | nil => simp at hmap
          | cons q qs' =>
            rcases hadj with ⟨hpq_adj, hqs_adj⟩
            have hq_map : (q :: qs').map color = j :: rest := by
              have hcons : (p' :: q :: qs').map color = i :: j :: rest := hmap
              exact (List.cons.inj hcons).2
            have hR_pos : 0 < (R q p_e).re :=
              (ih q).2.2.mpr ⟨q :: qs', rfl, by simpa using hlast, hq_map, hqs_adj⟩
            have hG_pos : 0 < pathGramReal L p' q :=
              (pathGramReal_pos_iff L p' q).mpr hpq_adj
            exact Finset.sum_pos' (fun x _ => hterm_nn x)
              ⟨q, Finset.mem_univ q, mul_pos hG_pos hR_pos⟩
    · simp only [hc, ↓reduceIte, Complex.zero_im, Complex.zero_re, le_refl,
        lt_self_iff_false, true_and, false_iff]
      rintro ⟨ps, hhead, _, hmap, _⟩
      cases ps with
      | nil => simp at hhead
      | cons p' ps' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        simp only [List.map_cons, List.cons.injEq] at hmap
        exact hc hmap.1

/-- **Path Walk Non-Vanishing Equivalence**:
    For any surjective coloring `color : Fin L → Fin h` and any nonempty word `w ≠ []`,
    `matWordProd (pathColorExp color) w ≠ 0` iff `w` is read along a lazy path walk on `Fin L`. -/
theorem matWordProd_pathColorExp_ne_zero_iff {h L : ℕ} (color : Fin L → Fin h)
    (hsurj : ∀ i : Fin h, ∃ p : Fin L, color p = i)
    {w : List (Fin h)} (hw : w ≠ []) :
    matWordProd (pathColorExp color) w ≠ 0 ↔
      ∃ ps : List (Fin L), ps.map color = w ∧ IsLazyAdj ps := by
  have hc_pos : ∀ i : Fin h, 0 < (1 : ℝ) / (colorCount color i : ℝ) := by
    intro i
    obtain ⟨p₀, hp₀⟩ := hsurj i
    have hcnt : 0 < colorCount color i :=
      Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩⟩
    exact one_div_pos.mpr (Nat.cast_pos.mpr hcnt)
  unfold pathColorExp
  rw [matWordProd_gramFactorExp_ne_zero_iff (isPD_pathGram L) (colorDiagProj color) hc_pos hw]
  let C := gramChainProd ((pathGramReal L).map Complex.ofReal) (colorDiagProj color) w
  constructor
  · intro hne
    have ⟨p_s, p_e, hpse⟩ : ∃ p_s p_e : Fin L, C p_s p_e ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
    have hspec := path_gramChainProd_entry_spec color hw p_s p_e
    dsimp only at hspec
    have hre_ne : (C p_s p_e).re ≠ 0 := by
      intro hr0
      apply hpse
      exact Complex.ext hr0 hspec.1
    have hre_pos : 0 < (C p_s p_e).re := lt_of_le_of_ne hspec.2.1 hre_ne.symm
    obtain ⟨ps, _, _, hmap, hadj⟩ := hspec.2.2.mp hre_pos
    exact ⟨ps, hmap, hadj⟩
  · rintro ⟨ps, hmap, hadj⟩
    have hps_ne : ps ≠ [] := by
      intro hnil; subst hnil; simp at hmap; exact hw hmap
    let p_s := ps.head hps_ne
    let p_e := ps.getLast hps_ne
    have hhead : ps.head? = some p_s := List.head?_eq_some_head hps_ne
    have hlast : ps.getLast? = some p_e := List.getLast?_eq_some_getLast hps_ne
    have hspec := path_gramChainProd_entry_spec color hw p_s p_e
    have hre_pos : 0 < (C p_s p_e).re := hspec.2.2.mpr ⟨ps, hhead, hlast, hmap, hadj⟩
    intro h0
    have hzero : (C p_s p_e).re = 0 := by
      change ((gramChainProd ((pathGramReal L).map Complex.ofReal) (colorDiagProj color) w) p_s p_e).re = 0
      rw [h0]
      simp
    linarith

/-! ### Five-Color Path `w_b = 0 (1 2 3)^b 4` and Directed Winding Potential `Δ` -/

/-- Five-hypothesis path coloring `w_b = 0 (1 2 3)^b 4` on `Fin (3 * b + 2)` (`b ≥ 1`). -/
def path5Color (b : ℕ) (p : Fin (3 * b + 2)) : Fin 5 :=
  if p.val = 0 then 0
  else if p.val = 3 * b + 1 then 4
  else ⟨(p.val - 1) % 3 + 1, by omega⟩

lemma path5Color_eq_zero_iff {b : ℕ} (p : Fin (3 * b + 2)) :
    path5Color b p = 0 ↔ p.val = 0 := by
  unfold path5Color
  by_cases h0 : p.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, iff_false]
    by_cases hlast : p.val = 3 * b + 1
    · simp [hlast]
    · simp [hlast, Fin.ext_iff]

lemma path5Color_eq_four_iff {b : ℕ} (p : Fin (3 * b + 2)) :
    path5Color b p = 4 ↔ p.val = 3 * b + 1 := by
  unfold path5Color
  by_cases h0 : p.val = 0
  · simp [h0]
  · by_cases hlast : p.val = 3 * b + 1
    · simp [hlast]
    · simp only [h0, hlast, ↓reduceIte, Fin.ext_iff, iff_false]
      change (p.val - 1) % 3 + 1 ≠ 4
      omega

lemma path5Color_surjective {b : ℕ} (hb : 1 ≤ b) :
    ∀ i : Fin 5, ∃ p : Fin (3 * b + 2), path5Color b p = i := by
  have hb0 : b ≠ 0 := by omega
  intro i
  fin_cases i
  · exact ⟨⟨0, by omega⟩, by simp [path5Color]⟩
  · exact ⟨⟨1, by omega⟩, by simp [path5Color, hb0]⟩
  · exact ⟨⟨2, by omega⟩, by
      have hne : (2 : ℕ) ≠ 3 * b + 1 := by omega
      unfold path5Color; simp [hne]⟩
  · exact ⟨⟨3, by omega⟩, by
      have hne : (3 : ℕ) ≠ 3 * b + 1 := by omega
      unfold path5Color; simp [hne]⟩
  · exact ⟨⟨3 * b + 1, by omega⟩, by simp [path5Color]⟩

/-- Directed five-color winding potential `Δ : Fin 5 → Fin 5 → ℤ`:
    `+1` on `0→1, 1→2, 2→3, 3→1, 3→4`, `-1` on their reverses, and `0` otherwise. -/
def windingDelta (x y : Fin 5) : ℤ :=
  if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨ (x = 3 ∧ y = 4) then 1
  else if (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 4 ∧ y = 3) then -1
  else 0

lemma windingDelta_self (x : Fin 5) : windingDelta x x = 0 := by
  fin_cases x <;> decide

lemma windingDelta_anticomm (x y : Fin 5) : windingDelta y x = - windingDelta x y := by
  fin_cases x <;> fin_cases y <;> decide

lemma windingDelta_path5Color_succ {b : ℕ} (hb : 1 ≤ b)
    (p q : Fin (3 * b + 2)) (hpq : q.val = p.val + 1) :
    windingDelta (path5Color b p) (path5Color b q) = 1 := by
  have hb0 : b ≠ 0 := by omega
  by_cases hp0 : p.val = 0
  · have hq1 : q.val = 1 := by omega
    have hc_p : path5Color b p = 0 := by simp [path5Color, hp0]
    have hc_q : path5Color b q = 1 := by simp [path5Color, hq1, hb0]
    rw [hc_p, hc_q]; decide
  · by_cases hpend : p.val = 3 * b
    · have hq_end : q.val = 3 * b + 1 := by omega
      have hmod : (3 * b - 1) % 3 + 1 = 3 := by omega
      have hc_p : path5Color b p = 3 := by
        simp [path5Color, hpend, hb0, hmod]
      have hc_q : path5Color b q = 4 := by
        simp [path5Color, hq_end]
      rw [hc_p, hc_q]; decide
    · have hp_ne_end : p.val ≠ 3 * b + 1 := by omega
      have hq0 : q.val ≠ 0 := by omega
      have hq_ne_end : q.val ≠ 3 * b + 1 := by omega
      have hc_p : path5Color b p = ⟨(p.val - 1) % 3 + 1, by omega⟩ := by
        simp [path5Color, hp0, hp_ne_end]
      have hc_q : path5Color b q = ⟨((p.val - 1) + 1) % 3 + 1, by omega⟩ := by
        unfold path5Color
        simp only [hq0, hq_ne_end, ↓reduceIte, Fin.ext_iff]
        omega
      rw [hc_p, hc_q]
      have hrem : (p.val - 1) % 3 = 0 ∨ (p.val - 1) % 3 = 1 ∨ (p.val - 1) % 3 = 2 := by omega
      rcases hrem with hr0 | hr1 | hr2
      · have h2 : ((p.val - 1) + 1) % 3 = 1 := by omega
        simp only [hr0, h2]; rfl
      · have h2 : ((p.val - 1) + 1) % 3 = 2 := by omega
        simp only [hr1, h2]; rfl
      · have h2 : ((p.val - 1) + 1) % 3 = 0 := by omega
        simp only [hr2, h2]; rfl

lemma windingDelta_path5Color_adj {b : ℕ} (hb : 1 ≤ b)
    (p q : Fin (3 * b + 2)) (hadj : p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1) :
    windingDelta (path5Color b p) (path5Color b q) = (q.val : ℤ) - (p.val : ℤ) := by
  have hcases : p.val = q.val ∨ q.val = p.val + 1 ∨ p.val = q.val + 1 := by omega
  rcases hcases with heq | hsucc | hpred
  · have hpq : p = q := Fin.ext heq
    subst hpq
    simp [windingDelta_self]
  · rw [windingDelta_path5Color_succ hb p q hsucc]
    omega
  · rw [windingDelta_anticomm, windingDelta_path5Color_succ hb q p hpred]
    omega

/-- Total `Δ`-winding number of a finite five-color word. -/
def wordWinding : List (Fin 5) → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => windingDelta x y + wordWinding (y :: rest)

/-- Telescoping identity: for ANY lazy walk `ps` on `w_b` (`b ≥ 1`), the total `Δ`-winding
    number of its color trace equals `(last_pos : ℤ) - (first_pos : ℤ)`. -/
theorem wordWinding_map_path5Color {b : ℕ} (hb : 1 ≤ b) :
    ∀ {ps : List (Fin (3 * b + 2))} (hps : ps ≠ []),
      IsLazyAdj ps →
      wordWinding (ps.map (path5Color b)) =
        ((ps.getLast hps).val : ℤ) - ((ps.head hps).val : ℤ)
  | [], hps, _ => False.elim (hps rfl)
  | [p], _, _ => by simp [wordWinding]
  | p :: q :: rest, _, hadj => by
    rcases hadj with ⟨hpq, hrest⟩
    have ih := wordWinding_map_path5Color hb (List.cons_ne_nil q rest) hrest
    simp only [List.map_cons] at ih ⊢
    rw [wordWinding, windingDelta_path5Color_adj hb p q hpq, ih]
    have hlast : (p :: q :: rest).getLast (List.cons_ne_nil p (q :: rest)) =
        (q :: rest).getLast (List.cons_ne_nil q rest) := rfl
    have hhead_p : ((p :: q :: rest).head (List.cons_ne_nil p (q :: rest))) = p := rfl
    have hhead_q : ((q :: rest).head (List.cons_ne_nil q rest)) = q := rfl
    rw [hlast, hhead_p, hhead_q]
    ring

/-- **Invariant `3b + 1` Winding Theorem**:
    Regardless of arbitrary reversals or lazy self-loops, every valid lazy walk on `w_b` (`b ≥ 1`)
    starting at endpoint `0` and ending at endpoint `3b + 1` (color `4`) has total `Δ`-winding
    identically equal to `3b + 1`. -/
theorem path5_walk_winding_eq_three_mul_add_one {b : ℕ} (hb : 1 ≤ b)
    {ps : List (Fin (3 * b + 2))} (hps : ps ≠ []) (hadj : IsLazyAdj ps)
    (hstart : path5Color b (ps.head hps) = 0)
    (hend : path5Color b (ps.getLast hps) = 4) :
    wordWinding (ps.map (path5Color b)) = (3 * b + 1 : ℤ) := by
  rw [wordWinding_map_path5Color hb hps hadj]
  have hs := (path5Color_eq_zero_iff _).mp hstart
  have he := (path5Color_eq_four_iff _).mp hend
  rw [hs, he]
  push_cast
  ring

lemma isLazyAdj_drop {L : ℕ} :
    ∀ (k : ℕ) {ps : List (Fin L)}, IsLazyAdj ps → IsLazyAdj (ps.drop k)
  | 0, _, h => h
  | k + 1, [], _ => trivial
  | k + 1, [_], _ => by cases k <;> trivial
  | k + 1, _ :: q :: rest, h => isLazyAdj_drop k h.2

lemma isLazyAdj_take {L : ℕ} :
    ∀ (k : ℕ) {ps : List (Fin L)}, IsLazyAdj ps → IsLazyAdj (ps.take k)
  | 0, _, _ => trivial
  | 1, [], _ => trivial
  | 1, _ :: _, _ => trivial
  | _ + 2, [], _ => trivial
  | _ + 2, [_], _ => trivial
  | k + 2, _ :: _ :: _, h => ⟨h.1, isLazyAdj_take (k + 1) h.2⟩

/-- **Mutual Spanning-Word Disjointness Across Distinct `b₁ ≠ b₂`**:
    No 5-hypothesis spanning word `w` can be simultaneously non-zero on `pathColorExp (path5Color b₁)`
    and `pathColorExp (path5Color b₂)` when `1 ≤ b₁`, `1 ≤ b₂`, and `b₁ ≠ b₂`. -/
theorem disjoint_spanning_words_path5 {b₁ b₂ : ℕ} (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    {w : List (Fin 5)} (hspan : IsSpanningWord w)
    (hne₁ : matWordProd (pathColorExp (path5Color b₁)) w ≠ 0)
    (hne₂ : matWordProd (pathColorExp (path5Color b₂)) w ≠ 0) :
    b₁ = b₂ := by
  have hw_ne : w ≠ [] := by
    intro hnil; subst hnil; exact List.not_mem_nil (hspan 0)
  obtain ⟨ps₁, hmap₁, hadj₁⟩ :=
    (matWordProd_pathColorExp_ne_zero_iff (path5Color b₁) (path5Color_surjective hb₁) hw_ne).mp hne₁
  obtain ⟨ps₂, hmap₂, hadj₂⟩ :=
    (matWordProd_pathColorExp_ne_zero_iff (path5Color b₂) (path5Color_surjective hb₂) hw_ne).mp hne₂
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp (hspan 0)
  obtain ⟨i₄, hi₄_lt, hi₄_eq⟩ := List.mem_iff_getElem.mp (hspan 4)
  have hlen₁ : ps₁.length = w.length := by simpa using congrArg List.length hmap₁
  have hlen₂ : ps₂.length = w.length := by simpa using congrArg List.length hmap₂
  -- Helper extracting head & last of slice `(ps.drop s).take (t - s + 1)` for `s ≤ t < ps.length`
  have hslice_winding : ∀ (b : ℕ) (hb : 1 ≤ b) (ps : List (Fin (3 * b + 2)))
      (hmap : ps.map (path5Color b) = w) (hadj : IsLazyAdj ps) (hlen : ps.length = w.length)
      (s t : ℕ) (hst : s ≤ t) (ht : t < w.length),
      wordWinding ((w.drop s).take (t - s + 1)) =
        ((ps[t]'(by omega)).val : ℤ) - ((ps[s]'(by omega)).val : ℤ) := by
    intro b hb ps hmap hadj hlen s t hst ht
    let sub := (ps.drop s).take (t - s + 1)
    have hsub_len : sub.length = t - s + 1 := by
      simp [sub, List.length_take, List.length_drop, hlen]
      omega
    have hsub_ne : sub ≠ [] := by
      intro hnil; rw [hnil] at hsub_len; simp at hsub_len
    have hsub_map : sub.map (path5Color b) = (w.drop s).take (t - s + 1) := by
      simp [sub, List.map_take, List.map_drop, hmap]
    have hsub_adj : IsLazyAdj sub := isLazyAdj_take _ (isLazyAdj_drop s hadj)
    rw [← hsub_map, wordWinding_map_path5Color hb hsub_ne hsub_adj]
    have hhead : sub.head hsub_ne = ps[s]'(by omega) := by
      rw [List.head_eq_getElem hsub_ne]
      simp [sub, List.getElem_take, List.getElem_drop]
    have hlast : sub.getLast hsub_ne = ps[t]'(by omega) := by
      rw [List.getLast_eq_getElem hsub_ne]
      have hidx : sub.length - 1 = t - s := by omega
      simp only [sub, List.getElem_take, List.getElem_drop, hidx]
      congr 1
      omega
    rw [hhead, hlast]
  have hp₁_0 : (ps₁[i₀]'(by omega)).val = 0 := by
    apply (path5Color_eq_zero_iff _).mp
    have h : (ps₁.map (path5Color b₁))[i₀]'(by simp [hlen₁]; exact hi₀_lt) = w[i₀]'hi₀_lt := by
      simp [hmap₁]
    simpa [hi₀_eq] using h
  have hp₁_4 : (ps₁[i₄]'(by omega)).val = 3 * b₁ + 1 := by
    apply (path5Color_eq_four_iff _).mp
    have h : (ps₁.map (path5Color b₁))[i₄]'(by simp [hlen₁]; exact hi₄_lt) = w[i₄]'hi₄_lt := by
      simp [hmap₁]
    simpa [hi₄_eq] using h
  have hp₂_0 : (ps₂[i₀]'(by omega)).val = 0 := by
    apply (path5Color_eq_zero_iff _).mp
    have h : (ps₂.map (path5Color b₂))[i₀]'(by simp [hlen₂]; exact hi₀_lt) = w[i₀]'hi₀_lt := by
      simp [hmap₂]
    simpa [hi₀_eq] using h
  have hp₂_4 : (ps₂[i₄]'(by omega)).val = 3 * b₂ + 1 := by
    apply (path5Color_eq_four_iff _).mp
    have h : (ps₂.map (path5Color b₂))[i₄]'(by simp [hlen₂]; exact hi₄_lt) = w[i₄]'hi₄_lt := by
      simp [hmap₂]
    simpa [hi₄_eq] using h
  rcases le_or_gt i₀ i₄ with hle | hgt
  · have hw₁ := hslice_winding b₁ hb₁ ps₁ hmap₁ hadj₁ hlen₁ i₀ i₄ hle hi₄_lt
    have hw₂ := hslice_winding b₂ hb₂ ps₂ hmap₂ hadj₂ hlen₂ i₀ i₄ hle hi₄_lt
    rw [hp₁_0, hp₁_4] at hw₁
    rw [hp₂_0, hp₂_4] at hw₂
    have heq : ((3 * b₁ + 1 : ℕ) : ℤ) - 0 = ((3 * b₂ + 1 : ℕ) : ℤ) - 0 := hw₁.symm.trans hw₂
    omega
  · have hle' : i₄ ≤ i₀ := le_of_lt hgt
    have hw₁ := hslice_winding b₁ hb₁ ps₁ hmap₁ hadj₁ hlen₁ i₄ i₀ hle' hi₀_lt
    have hw₂ := hslice_winding b₂ hb₂ ps₂ hmap₂ hadj₂ hlen₂ i₄ i₀ hle' hi₀_lt
    rw [hp₁_0, hp₁_4] at hw₁
    rw [hp₂_0, hp₂_4] at hw₂
    have heq : (0 : ℤ) - ((3 * b₁ + 1 : ℕ) : ℤ) = (0 : ℤ) - ((3 * b₂ + 1 : ℕ) : ℤ) :=
      hw₁.symm.trans hw₂
    omega

/-! ### Extension to `h ≥ 5`, Missing-One Classical Marker Block, and Direct-Sum Assembly -/

/-- Projection `Fin h → Fin 5` mapping `0..4` to `0..4` and all extra hypotheses `≥ 5` to `0`. -/
def projToFin5 {h : ℕ} (i : Fin h) : Fin 5 :=
  if hi : i.val < 5 then ⟨i.val, hi⟩ else 0

/-- `h`-hypothesis path block (`h ≥ 5`) of parameter `b ≥ 1`, duplicating row `0` on labels `≥ 5`. -/
def pathHExp (h b : ℕ) : Experiment h (3 * b + 2) :=
  fun i => pathColorExp (path5Color b) (projToFin5 i)

lemma isValidExperiment_pathHExp {h b : ℕ} (hb : 1 ≤ b) :
    IsValidExperiment (pathHExp h b) :=
  fun i => isValidExperiment_pathColorExp (path5Color b) (path5Color_surjective hb) (projToFin5 i)

lemma matWordProd_pathHExp_eq (h b : ℕ) (w : List (Fin h)) :
    matWordProd (pathHExp h b) w = matWordProd (pathColorExp (path5Color b)) (w.map projToFin5) := by
  unfold matWordProd pathHExp
  rw [List.map_map]
  rfl

lemma isSpanningWord_map_projToFin5 {h : ℕ} (hh : 5 ≤ h) {w : List (Fin h)}
    (hspan : IsSpanningWord w) :
    IsSpanningWord (w.map projToFin5) := by
  intro j
  let j_h : Fin h := ⟨j.val, lt_of_lt_of_le j.isLt hh⟩
  have hmem : j_h ∈ w := hspan j_h
  have hproj : projToFin5 j_h = j := by
    simp [projToFin5, j_h, j.isLt]
  rw [← hproj]
  exact List.mem_map_of_mem hmem

/-- Explicit `h`-hypothesis spanning word for `pathHExp h b` (`h ≥ 5`, `b ≥ 1`):
    visits all labels `i` with `projToFin5 i = 0` while staying lazily at vertex `0`,
    then traverses the straight-line path `1, 2, ..., 3b + 1`. -/
def canonicalPathHSpanningWord (h : ℕ) (hh : 5 ≤ h) (b : ℕ) : List (Fin h) :=
  ((List.finRange h).filter (fun i => projToFin5 i == 0)) ++
    ((List.finRange (3 * b + 2)).drop 1).map
      (fun p => ⟨(path5Color b p).val, lt_of_lt_of_le (path5Color b p).isLt hh⟩)

lemma hasSpanningWord_canonicalPathH {h b : ℕ} (hh : 5 ≤ h) (hb : 1 ≤ b) :
    IsSpanningWord (canonicalPathHSpanningWord h hh b) ∧
    matWordProd (pathHExp h b) (canonicalPathHSpanningWord h hh b) ≠ 0 := by
  let w := canonicalPathHSpanningWord h hh b
  have hspan : IsSpanningWord w := by
    intro i
    dsimp [w, canonicalPathHSpanningWord]
    rw [List.mem_append]
    by_cases hp0 : projToFin5 i = 0
    · left
      simp [List.mem_finRange, hp0]
    · right
      have hi5 : i.val < 5 := by
        by_contra hge
        exact hp0 (by simp [projToFin5, hge])
      have hi_ne0 : i.val ≠ 0 := by
        intro h0
        apply hp0
        simp [projToFin5, h0]
      obtain ⟨p, hp⟩ := path5Color_surjective hb ⟨i.val, hi5⟩
      have hp_ne0 : p.val ≠ 0 := by
        intro h0
        have hc0 : path5Color b p = 0 := (path5Color_eq_zero_iff p).mpr h0
        rw [hp] at hc0
        exact hi_ne0 (congrArg Fin.val hc0)
      have hp_drop : p ∈ (List.finRange (3 * b + 2)).drop 1 := by
        have hpos : 1 ≤ p.val := by omega
        rw [List.mem_iff_getElem]
        refine ⟨p.val - 1, ?_, ?_⟩
        · simp [List.length_finRange]; omega
        · simp only [List.getElem_drop, List.getElem_finRange]
          ext; simp; omega
      rw [List.mem_map]
      refine ⟨p, hp_drop, ?_⟩
      ext
      simpa using congrArg Fin.val hp
  refine ⟨hspan, ?_⟩
  rw [matWordProd_pathHExp_eq]
  let zeros := (List.finRange h).filter (fun i : Fin h => projToFin5 i == 0)
  let ps : List (Fin (3 * b + 2)) :=
    List.replicate zeros.length ⟨0, by omega⟩ ++ (List.finRange (3 * b + 2)).drop 1
  have hw5_ne : (w.map projToFin5) ≠ [] := by
    intro hnil
    have h0 := isSpanningWord_map_projToFin5 hh hspan 0
    rw [hnil] at h0; exact List.not_mem_nil h0
  rw [matWordProd_pathColorExp_ne_zero_iff (path5Color b) (path5Color_surjective hb) hw5_ne]
  refine ⟨ps, ?_, ?_⟩
  · dsimp [ps, w, canonicalPathHSpanningWord, zeros]
    rw [List.map_append, List.map_append, List.map_replicate, List.map_map]
    congr 1
    · have h0_eq : path5Color b (0 : Fin (3 * b + 2)) = 0 := by simp [path5Color]
      rw [h0_eq]
      have hall0 : ∀ y ∈ zeros.map projToFin5, y = (0 : Fin 5) := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hflt := List.mem_filter.mp hx
        simpa using hflt.2
      have hrep := list_eq_replicate_of_forall_eq hall0
      simpa using hrep.symm
    · refine List.map_congr_left fun p _ => ?_
      dsimp [Function.comp, projToFin5]
      simp [(path5Color b p).isLt]
  · -- Prove `IsLazyAdj ps`: prefix of `0`s followed by `1, 2, ..., 3b + 1`!
    have hdrop_eq : (List.finRange (3 * b + 2)).drop 1 =
        (List.range (3 * b + 1)).pmap (fun k hk => (⟨k + 1, hk⟩ : Fin (3 * b + 2)))
          (fun k hk => by simp at hk; omega) := by
      apply List.ext_getElem
      · simp
      · intro n h1 h2
        simp [List.getElem_finRange]
    have hfin_adj : ∀ (m start : ℕ) (hbound : start + m ≤ 3 * b + 2),
        IsLazyAdj ((List.range m).pmap (fun k hk => (⟨start + k, hk⟩ : Fin (3 * b + 2)))
          (fun k hk => by simp at hk; omega)) := by
      intro m
      induction m with
      | zero => intros; trivial
      | succ m ih =>
        intro start hbound
        cases m with
        | zero => simp [IsLazyAdj]
        | succ m' =>
          have hpmap : ∀ (r s : ℕ) (hb : s + (r + 1) ≤ 3 * b + 2),
              (List.range (r + 1)).pmap (fun k hk => (⟨s + k, hk⟩ : Fin (3 * b + 2)))
                (fun k hk => by simp at hk; omega) =
              ⟨s, by omega⟩ ::
                (List.range r).pmap (fun k hk => (⟨(s + 1) + k, hk⟩ : Fin (3 * b + 2)))
                  (fun k hk => by simp at hk; omega) := by
            intro r s hb
            apply List.ext_getElem
            · simp
            · intro idx h_l h_r
              cases idx with
              | zero => simp
              | succ idx' => simp; omega
          rw [hpmap (m' + 1) start hbound, hpmap m' (start + 1) (by omega)]
          refine ⟨⟨by simp; omega, by simp⟩, ?_⟩
          rw [← hpmap m' (start + 1) (by omega)]
          exact ih (start + 1) (by omega)
    have htail_adj : IsLazyAdj ((List.finRange (3 * b + 2)).drop 1) := by
      rw [hdrop_eq]
      have h := hfin_adj (3 * b + 1) 1 (by omega)
      have heq : (List.range (3 * b + 1)).pmap (fun k hk => (⟨k + 1, hk⟩ : Fin (3 * b + 2)))
          (fun k hk => by simp at hk; omega) =
          (List.range (3 * b + 1)).pmap (fun k hk => (⟨1 + k, hk⟩ : Fin (3 * b + 2)))
          (fun k hk => by simp at hk; omega) := by
        apply List.ext_getElem
        · simp
        · intro idx _ _
          simp [Nat.add_comm]
      rwa [heq]
    have hhead_tail : ((List.finRange (3 * b + 2)).drop 1) =
        ⟨1, by omega⟩ :: ((List.finRange (3 * b + 2)).drop 2) := by
      apply List.ext_getElem
      · simp
      · intro idx _ _
        cases idx with
        | zero =>
          rw [List.getElem_drop, List.getElem_cons_zero, List.getElem_finRange]
          ext; simp
        | succ idx' =>
          rw [List.getElem_drop, List.getElem_cons_succ, List.getElem_drop,
            List.getElem_finRange, List.getElem_finRange]
          ext; simp; omega
    have hrep_adj : ∀ k : ℕ,
        IsLazyAdj (List.replicate k (⟨0, by omega⟩ : Fin (3 * b + 2)) ++
          (List.finRange (3 * b + 2)).drop 1) := by
      intro k
      induction k with
      | zero => simpa using htail_adj
      | succ k ih =>
        cases k with
        | zero =>
          change IsLazyAdj (⟨0, by omega⟩ :: (List.finRange (3 * b + 2)).drop 1)
          rw [hhead_tail] at htail_adj ⊢
          exact ⟨⟨by simp, by simp⟩, htail_adj⟩
        | succ k' =>
          simp only [List.replicate_succ, List.cons_append] at ih ⊢
          exact ⟨⟨by simp, by simp⟩, ih⟩
    exact hrep_adj zeros.length

lemma disjoint_spanning_words_pathH {h b₁ b₂ : ℕ} (hh : 5 ≤ h) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    {w : List (Fin h)} (hspan : IsSpanningWord w)
    (hne₁ : matWordProd (pathHExp h b₁) w ≠ 0)
    (hne₂ : matWordProd (pathHExp h b₂) w ≠ 0) :
    b₁ = b₂ := by
  rw [matWordProd_pathHExp_eq] at hne₁ hne₂
  exact disjoint_spanning_words_path5 hb₁ hb₂ (isSpanningWord_map_projToFin5 hh hspan) hne₁ hne₂

/-- Missing-one classical marker experiment on `Fin h` (`h ≥ 3`):
    hypothesis `i` puts weight `0` on coordinate `i` and `1 / (h - 1)` on all `k ≠ i`. -/
def missingOneMarkerWeight (h : ℕ) (i k : Fin h) : ℝ :=
  if k = i then 0 else 1 / ((h : ℝ) - 1)

def missingOneMarkerExp (h : ℕ) : Experiment h h :=
  fun i => Matrix.diagonal (fun k : Fin h => (missingOneMarkerWeight h i k : ℂ))

lemma isPairwiseNonOrthogonal_missingOneMarkerExp {h : ℕ} (hh : 3 ≤ h) :
    IsPairwiseNonOrthogonal (missingOneMarkerExp h) := by
  have hh_pos : 0 < h := by omega
  have hden_pos : (0 : ℝ) < (h : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hh
    linarith
  have hw_nn : ∀ (i k : Fin h), 0 ≤ missingOneMarkerWeight h i k := by
    intro i k
    unfold missingOneMarkerWeight
    by_cases hki : k = i
    · simp [hki]
    · simp only [hki, ↓reduceIte]
      exact le_of_lt (one_div_pos.mpr hden_pos)
  refine ⟨hh_pos, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · refine ⟨?_, fun v => ?_⟩
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [missingOneMarkerExp, conjTranspose_apply]
      · simp [missingOneMarkerExp, conjTranspose_apply,
          Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]
    · simp only [missingOneMarkerExp, vecQuad, mulVec, dotProduct, Matrix.diagonal_apply,
        Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have hmul : (starRingEnd ℂ) (v k) * ((missingOneMarkerWeight h i k : ℂ) * v k) =
            ((missingOneMarkerWeight h i k * Complex.normSq (v k) : ℝ) : ℂ) := by
          calc (starRingEnd ℂ) (v k) * ((missingOneMarkerWeight h i k : ℂ) * v k)
              = (missingOneMarkerWeight h i k : ℂ) * (v k * (starRingEnd ℂ) (v k)) := by ring
            _ = (missingOneMarkerWeight h i k : ℂ) * (Complex.normSq (v k) : ℂ) := by
                  rw [Complex.mul_conj]
            _ = ((missingOneMarkerWeight h i k * Complex.normSq (v k) : ℝ) : ℂ) := by
                  push_cast; rfl
        rw [hmul, Complex.ofReal_re]
        exact mul_nonneg (hw_nn i k) (Complex.normSq_nonneg (v k))
      · intro q _ hqk; simp [hqk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ k))
  · simp only [missingOneMarkerExp, Matrix.trace, Matrix.diag, Matrix.diagonal_apply,
      missingOneMarkerWeight]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, Complex.ofReal_zero, zero_add]
    have herase : ∀ k ∈ Finset.univ.erase i,
        (((if k = i then (0 : ℝ) else 1 / ((h : ℝ) - 1)) : ℝ) : ℂ) =
          ((1 / ((h : ℝ) - 1) : ℝ) : ℂ) := by
      intro k hk
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp [hki]
    rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : ((h - 1 : ℕ) : ℂ) = (h : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
    rw [hcard]
    have hneC : ((h : ℂ) - 1) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    push_cast
    exact mul_one_div_cancel hneC
  · -- Existence of `k ≠ i` and `k ≠ j` since `h ≥ 3`
    have hcard_rest : 0 < ((Finset.univ.erase i).erase j).card := by
      by_cases hij : j = i
      · subst hij
        rw [Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp; omega
      · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp; omega
    obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp hcard_rest
    have hkj : k₀ ≠ j := (Finset.mem_erase.mp hk₀).1
    have hki : k₀ ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀).2).1
    simp only [missingOneMarkerExp, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
      Matrix.diagonal_apply, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · have hc : ((missingOneMarkerWeight h i k : ℂ) * (missingOneMarkerWeight h j k : ℂ)).re =
          missingOneMarkerWeight h i k * missingOneMarkerWeight h j k := by
        norm_cast
      rw [hc]
      exact mul_nonneg (hw_nn i k) (hw_nn j k)
    · have hc : ((missingOneMarkerWeight h i k₀ : ℂ) * (missingOneMarkerWeight h j k₀ : ℂ)).re =
          missingOneMarkerWeight h i k₀ * missingOneMarkerWeight h j k₀ := by
        norm_cast
      rw [hc]
      simp only [missingOneMarkerWeight, hki, hkj, ↓reduceIte]
      exact mul_pos (one_div_pos.mpr hden_pos) (one_div_pos.mpr hden_pos)

/-- `missingOneMarkerExp h` admits NO non-zero spanning word! -/
lemma matWordProd_missingOneMarkerExp_eq_zero_of_spanning {h : ℕ}
    {w : List (Fin h)} (hspan : IsSpanningWord w) :
    matWordProd (missingOneMarkerExp h) w = 0 := by
  have hdiag : ∀ u : List (Fin h),
      matWordProd (missingOneMarkerExp h) u =
        Matrix.diagonal (fun k : Fin h =>
          (u.map (fun i => (missingOneMarkerWeight h i k : ℂ))).prod) := by
    intro u
    induction u with
    | nil => simp [diagonal_one]
    | cons i u ih =>
      rw [matWordProd_cons, ih, missingOneMarkerExp, Matrix.diagonal_mul_diagonal]
      simp
  rw [hdiag w]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq, Matrix.zero_apply]
    apply List.prod_eq_zero
    rw [List.mem_map]
    exact ⟨a, hspan a, by simp [missingOneMarkerWeight]⟩
  · simp [Matrix.diagonal_apply_ne _ hab]

/-! ### Block-Diagonal Direct Sum Combinator for Experiments -/

/-- Block-diagonal direct sum `A ⊕ B` on `Fin (d₁ + d₂)` via `finSumFinEquiv`. -/
def blockDiagMat {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

lemma blockDiagMat_mul {d₁ d₂ : ℕ}
    (A₁ A₂ : Matrix (Fin d₁) (Fin d₁) ℂ) (B₁ B₂ : Matrix (Fin d₂) (Fin d₂) ℂ) :
    blockDiagMat A₁ B₁ * blockDiagMat A₂ B₂ = blockDiagMat (A₁ * A₂) (B₁ * B₂) := by
  unfold blockDiagMat
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma blockDiagMat_smul {d₁ d₂ : ℕ} (c : ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    c • blockDiagMat A B = blockDiagMat (c • A) (c • B) := by
  ext i j
  unfold blockDiagMat
  obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective j
  cases s₁ <;> cases s₂ <;> simp

lemma blockDiagMat_eq_zero_iff {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    blockDiagMat A B = 0 ↔ A = 0 ∧ B = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
      simpa [blockDiagMat] using hij
    · ext i j
      have hij := congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
      simpa [blockDiagMat] using hij
  · rintro ⟨rfl, rfl⟩
    ext i j
    obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective j
    cases s₁ <;> cases s₂ <;> simp [blockDiagMat]

lemma blockDiagMat_trace {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix.trace (blockDiagMat A B) = Matrix.trace A + Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag, blockDiagMat]
  rw [← finSumFinEquiv.sum_comp]
  simp [Fintype.sum_sum_type]

lemma isPSD_blockDiagMat {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (blockDiagMat A B) := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    obtain ⟨s₁, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨s₂, rfl⟩ := finSumFinEquiv.surjective j
    cases s₁ with
    | inl i₁ =>
      cases s₂ with
      | inl j₁ =>
        have h := congrFun (congrFun hA.1.eq i₁) j₁
        simpa [blockDiagMat, conjTranspose_apply] using h
      | inr j₂ => simp [blockDiagMat, conjTranspose_apply]
    | inr i₂ =>
      cases s₂ with
      | inl j₁ => simp [blockDiagMat, conjTranspose_apply]
      | inr j₂ =>
        have h := congrFun (congrFun hB.1.eq i₂) j₂
        simpa [blockDiagMat, conjTranspose_apply] using h
  · have hq : vecQuad (blockDiagMat A B) v =
        vecQuad A (fun i => v (finSumFinEquiv (Sum.inl i))) +
        vecQuad B (fun j => v (finSumFinEquiv (Sum.inr j))) := by
      simp only [vecQuad, mulVec, dotProduct, blockDiagMat, Pi.star_apply]
      rw [← finSumFinEquiv.sum_comp]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← finSumFinEquiv.sum_comp]
        simp [Fintype.sum_sum_type]
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [← finSumFinEquiv.sum_comp]
        simp [Fintype.sum_sum_type]
    rw [hq, Complex.add_re]
    exact add_nonneg (hA.2 _) (hB.2 _)

/-- Equal-weight (`1/2, 1/2`) block-diagonal direct sum of two `h`-hypothesis experiments. -/
def expDirectSum {h d₁ d₂ : ℕ} (A : Experiment h d₁) (B : Experiment h d₂) :
    Experiment h (d₁ + d₂) :=
  fun i => blockDiagMat (((1 / 2 : ℝ) : ℂ) • A i) (((1 / 2 : ℝ) : ℂ) • B i)

lemma isValidExperiment_expDirectSum {h d₁ d₂ : ℕ}
    {A : Experiment h d₁} {B : Experiment h d₂}
    (hA : IsValidExperiment A) (hB : IsValidExperiment B) :
    IsValidExperiment (expDirectSum A B) := by
  intro i
  refine ⟨isPSD_blockDiagMat ((hA i).1.smul_real (by norm_num))
    ((hB i).1.smul_real (by norm_num)), ?_⟩
  simp only [expDirectSum, blockDiagMat_trace, Matrix.trace_smul, (hA i).2, (hB i).2, smul_eq_mul]
  norm_num

lemma isPairwiseNonOrthogonal_expDirectSum_right {h d₁ d₂ : ℕ}
    {A : Experiment h d₁} {B : Experiment h d₂}
    (hA : IsValidExperiment A) (hB : IsPairwiseNonOrthogonal B) :
    IsPairwiseNonOrthogonal (expDirectSum A B) := by
  refine ⟨by have := hB.1; omega, isValidExperiment_expDirectSum hA hB.2.1, fun i j => ?_⟩
  simp only [expDirectSum, blockDiagMat_mul, blockDiagMat_trace, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul, Complex.add_re]
  have h1 : (((((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) * Matrix.trace (A i * A j)).re) =
      (1 / 4 : ℝ) * (Matrix.trace (A i * A j)).re := by
    have hc : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h2 : (((((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) * Matrix.trace (B i * B j)).re) =
      (1 / 4 : ℝ) * (Matrix.trace (B i * B j)).re := by
    have hc : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [h1, h2]
  have hAnn : 0 ≤ (Matrix.trace (A i * A j)).re :=
    trace_mul_re_nonneg_of_isPSD (hA i).1 (hA j).1
  have hBpos : 0 < (Matrix.trace (B i * B j)).re := hB.2.2 i j
  linarith

lemma matWordProd_expDirectSum_nonempty {h d₁ d₂ : ℕ}
    (A : Experiment h d₁) (B : Experiment h d₂) :
    ∀ {w : List (Fin h)}, w ≠ [] →
      matWordProd (expDirectSum A B) w =
        (((1 / 2 : ℝ) : ℂ) ^ w.length) • blockDiagMat (matWordProd A w) (matWordProd B w)
  | [], hne => False.elim (hne rfl)
  | [i], _ => by
    simp [expDirectSum, blockDiagMat_smul]
  | i :: j :: rest, _ => by
    have ih := matWordProd_expDirectSum_nonempty A B (List.cons_ne_nil j rest)
    rw [matWordProd_cons, ih]
    simp only [expDirectSum, List.length_cons, pow_succ]
    rw [Matrix.mul_smul, blockDiagMat_mul, Matrix.smul_mul, Matrix.smul_mul,
      ← blockDiagMat_smul, smul_smul]
    rfl

lemma matWordProd_expDirectSum_ne_zero_iff {h d₁ d₂ : ℕ}
    (A : Experiment h d₁) (B : Experiment h d₂) {w : List (Fin h)} (hw : w ≠ []) :
    matWordProd (expDirectSum A B) w ≠ 0 ↔
      matWordProd A w ≠ 0 ∨ matWordProd B w ≠ 0 := by
  rw [matWordProd_expDirectSum_nonempty A B hw]
  have hpow : (((1 / 2 : ℝ) : ℂ) ^ w.length) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  rw [smul_ne_zero_iff, and_iff_right hpow]
  constructor
  · intro hne
    by_contra hboth
    push Not at hboth
    exact hne ((blockDiagMat_eq_zero_iff _ _).mpr hboth)
  · intro hor hzero
    have hboth := (blockDiagMat_eq_zero_iff _ _).mp hzero
    rcases hor with h1 | h2
    · exact h1 hboth.1
    · exact h2 hboth.2

/-! ### Iterated Direct-Sum Catalyst Assembly for Arbitrary Downward-Closed Families -/

/-- Dimension of the iterated direct sum of `pathHExp h b` over a list of parameters `bs`,
    terminated by `missingOneMarkerExp h`. -/
def pathListSumDim (h : ℕ) : List ℕ → ℕ
  | [] => h
  | b :: bs => (3 * b + 2) + pathListSumDim h bs

/-- Iterated direct sum `(⨁_{b ∈ bs} pathHExp h b) ⊕ missingOneMarkerExp h`. -/
def pathListSumExp (h : ℕ) : (bs : List ℕ) → Experiment h (pathListSumDim h bs)
  | [] => missingOneMarkerExp h
  | b :: bs => expDirectSum (pathHExp h b) (pathListSumExp h bs)

lemma isPairwiseNonOrthogonal_pathListSumExp {h : ℕ} (hh : 5 ≤ h) :
    ∀ {bs : List ℕ}, (∀ b ∈ bs, 1 ≤ b) → IsPairwiseNonOrthogonal (pathListSumExp h bs)
  | [], _ => isPairwiseNonOrthogonal_missingOneMarkerExp (by omega)
  | b :: bs, hbs =>
    isPairwiseNonOrthogonal_expDirectSum_right
      (isValidExperiment_pathHExp (hbs b List.mem_cons_self))
      (isPairwiseNonOrthogonal_pathListSumExp hh
        (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')))

lemma matWordProd_pathListSumExp_spanning_ne_zero_iff {h : ℕ} (hh : 5 ≤ h)
    {w : List (Fin h)} (hspan : IsSpanningWord w) :
    ∀ (bs : List ℕ),
      matWordProd (pathListSumExp h bs) w ≠ 0 ↔
        ∃ b ∈ bs, matWordProd (pathHExp h b) w ≠ 0
  | [] => by
    change matWordProd (missingOneMarkerExp h) w ≠ 0 ↔ _
    rw [matWordProd_missingOneMarkerExp_eq_zero_of_spanning hspan]
    simp
  | b :: bs => by
    have hw_ne : w ≠ [] := by
      intro hnil; subst hnil; exact List.not_mem_nil (hspan ⟨0, by omega⟩)
    change matWordProd (expDirectSum (pathHExp h b) (pathListSumExp h bs)) w ≠ 0 ↔ _
    rw [matWordProd_expDirectSum_ne_zero_iff _ _ hw_ne,
      matWordProd_pathListSumExp_spanning_ne_zero_iff hh hspan bs]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- **`h ≥ 5` Complete Quantum Realization Theorem for Arbitrary Downward-Closed Families**:
    For every `h ≥ 5`, every `r ∈ ℕ`, and every subset family `U ⊆ P(Fin r)` containing `∅`
    that is downward closed (`D₁ ⊆ D₂ → D₂ ∈ U → D₁ ∈ U`), there exist explicit finite dimensions
    `d : Fin r → ℕ` and an explicit family of valid, pairwise non-orthogonal `h`-hypothesis
    quantum catalysts `K : (a : Fin r) → Experiment h (d a)` such that for all `D ⊆ Fin r`,
    `HasCommonSpanningWord K D ↔ D ∈ U`. -/
theorem h_ge_five_complete_downward_closed_realization
    {h : ℕ} (hh : 5 ≤ h) (r : ℕ)
    (U : Finset (Finset (Fin r)))
    (hempty : ∅ ∈ U)
    (hdown : ∀ {D₁ D₂ : Finset (Fin r)}, D₁ ⊆ D₂ → D₂ ∈ U → D₁ ∈ U) :
    ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
      (∀ a : Fin r, IsPairwiseNonOrthogonal (K a)) ∧
      (∀ D : Finset (Fin r), HasCommonSpanningWord K D ↔ D ∈ U) := by
  classical
  let U_list : List (Finset (Fin r)) := (U.erase ∅).toList
  let pairs : List (Finset (Fin r) × ℕ) :=
    (List.range U_list.length).pmap (fun idx hidx => (U_list[idx]'hidx, idx + 1))
      (fun _ hidx => List.mem_range.mp hidx)
  let bsFor : Fin r → List ℕ := fun a =>
    (pairs.filter (fun p => decide (a ∈ p.1))).map Prod.snd
  let d : Fin r → ℕ := fun a => pathListSumDim h (bsFor a)
  let K : (a : Fin r) → Experiment h (d a) := fun a => pathListSumExp h (bsFor a)
  have hpairs_pos : ∀ p ∈ pairs, 1 ≤ p.2 := by
    intro p hp
    rcases List.mem_pmap.mp hp with ⟨idx, _, rfl⟩
    omega
  have hpairs_in_U : ∀ p ∈ pairs, p.1 ∈ U := by
    intro p hp
    rcases List.mem_pmap.mp hp with ⟨idx, hidx, rfl⟩
    have hlt : idx < U_list.length := List.mem_range.mp hidx
    have hmem_list : U_list[idx]'hlt ∈ U_list := List.getElem_mem _
    have hmem_erase : U_list[idx]'hlt ∈ U.erase ∅ :=
      Finset.mem_toList.mp hmem_list
    exact Finset.mem_of_mem_erase hmem_erase
  have hpairs_inj_b : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 = p₂.2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases List.mem_pmap.mp hp₁ with ⟨idx₁, _, rfl⟩
    rcases List.mem_pmap.mp hp₂ with ⟨idx₂, _, rfl⟩
    dsimp only at heq
    have hidx_eq : idx₁ = idx₂ := by omega
    subst hidx_eq
    rfl
  have hbs_pos : ∀ (a : Fin r), ∀ b ∈ bsFor a, 1 ≤ b := by
    intro a b hb
    rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
    exact hpairs_pos p (List.mem_filter.mp hp).1
  refine ⟨d, K, fun a => isPairwiseNonOrthogonal_pathListSumExp hh (hbs_pos a), fun D => ?_⟩
  by_cases hD_empty : D = ∅
  · subst hD_empty
    exact ⟨fun _ => hempty, fun _ => hasCommonSpanningWord_empty K⟩
  · have ⟨a₀, ha₀⟩ : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD_empty
    constructor
    · rintro ⟨w, hspan, hall⟩
      have ha₀_ne : matWordProd (pathListSumExp h (bsFor a₀)) w ≠ 0 := hall a₀ ha₀
      rw [matWordProd_pathListSumExp_spanning_ne_zero_iff hh hspan] at ha₀_ne
      rcases ha₀_ne with ⟨b₀, hb₀_in, hw_b₀⟩
      rcases List.mem_map.mp hb₀_in with ⟨p₀, hp₀_flt, rfl⟩
      have hp₀_mem : p₀ ∈ pairs := (List.mem_filter.mp hp₀_flt).1
      have hsub_p₀ : D ⊆ p₀.1 := by
        intro a ha
        have ha_ne : matWordProd (pathListSumExp h (bsFor a)) w ≠ 0 := hall a ha
        rw [matWordProd_pathListSumExp_spanning_ne_zero_iff hh hspan] at ha_ne
        rcases ha_ne with ⟨b_a, hb_a_in, hw_ba⟩
        rcases List.mem_map.mp hb_a_in with ⟨p_a, hp_a_flt, rfl⟩
        have hp_a_mem : p_a ∈ pairs := (List.mem_filter.mp hp_a_flt).1
        have hb_eq : p₀.2 = p_a.2 :=
          disjoint_spanning_words_pathH hh (hpairs_pos p₀ hp₀_mem)
            (hpairs_pos p_a hp_a_mem) hspan hw_b₀ hw_ba
        have hp_eq : p₀ = p_a := hpairs_inj_b p₀ hp₀_mem p_a hp_a_mem hb_eq
        subst hp_eq
        simpa using (List.mem_filter.mp hp_a_flt).2
      exact hdown hsub_p₀ (hpairs_in_U p₀ hp₀_mem)
    · intro hDU
      have hD_erase : D ∈ U.erase ∅ := Finset.mem_erase.mpr ⟨hD_empty, hDU⟩
      have hD_list : D ∈ U_list := Finset.mem_toList.mpr hD_erase
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hD_list
      let p : Finset (Fin r) × ℕ := (U_list[idx]'hidx_lt, idx + 1)
      have hp_mem : p ∈ pairs := by
        rw [List.mem_pmap]
        exact ⟨idx, List.mem_range.mpr hidx_lt, rfl⟩
      obtain ⟨hspan_p, hne_p⟩ :=
        hasSpanningWord_canonicalPathH hh (by dsimp [p]; omega : 1 ≤ p.2)
      refine ⟨canonicalPathHSpanningWord h hh p.2, hspan_p, fun a ha => ?_⟩
      change matWordProd (pathListSumExp h (bsFor a)) (canonicalPathHSpanningWord h hh p.2) ≠ 0
      rw [matWordProd_pathListSumExp_spanning_ne_zero_iff hh hspan_p]
      refine ⟨p.2, ?_, hne_p⟩
      rw [List.mem_map]
      refine ⟨p, List.mem_filter.mpr ⟨hp_mem, ?_⟩, rfl⟩
      simpa [p, hidx_eq] using ha

/-- **Unbounded All-Way Synergy Corollary for `h ≥ 5`**:
    For every `h ≥ 5` and arbitrarily large `r ≥ 2`, there exists an explicit `r`-catalyst
    family of valid pairwise non-orthogonal `h`-hypothesis quantum experiments exhibiting
    minimal `r`-way catalytic synergy (`IsMinimalAllWaySynergy K`), with `r` maximal spanning subsets. -/
theorem h_ge_five_unbounded_minimal_synergy
    {h : ℕ} (hh : 5 ≤ h) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (d : Fin r → ℕ) (K : (a : Fin r) → Experiment h (d a)),
      (∀ a : Fin r, IsPairwiseNonOrthogonal (K a)) ∧
      IsMinimalAllWaySynergy K ∧
      r ≤ (maximalSpanningSubsets K).card := by
  classical
  let U : Finset (Finset (Fin r)) := Finset.univ.erase Finset.univ
  have hempty : ∅ ∈ U := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ ∅⟩
    intro heq
    have : (⟨0, hr⟩ : Fin r) ∈ (∅ : Finset (Fin r)) := by
      rw [heq]; exact Finset.mem_univ _
    exact Finset.notMem_empty _ this
  have hdown : ∀ {D₁ D₂ : Finset (Fin r)}, D₁ ⊆ D₂ → D₂ ∈ U → D₁ ∈ U := by
    intro D₁ D₂ hsub hD₂
    have hne : D₂ ≠ Finset.univ := (Finset.mem_erase.mp hD₂).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ D₁⟩
    intro hD₁_univ
    rw [hD₁_univ] at hsub
    exact hne (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
  obtain ⟨d, K, hno, hreal⟩ :=
    h_ge_five_complete_downward_closed_realization hh r U hempty hdown
  have hsyn : IsMinimalAllWaySynergy K := by
    refine ⟨fun D hD => (hreal D).mpr (Finset.mem_erase.mpr ⟨hD, Finset.mem_univ D⟩), ?_⟩
    rw [hreal Finset.univ]
    exact Finset.notMem_erase Finset.univ Finset.univ
  exact ⟨d, K, hno, hsyn, le_card_maximalSpanningSubsets_of_minimalSynergy hsyn⟩

end MultiHypCatalysis
