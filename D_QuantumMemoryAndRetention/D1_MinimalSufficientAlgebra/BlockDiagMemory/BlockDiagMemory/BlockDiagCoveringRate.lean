import BlockDiagMemory.JointExponentSpectral

/-!
# Direct-Sum Quantum Memory Channels and Bipartite Edge-Covering Rate Criterion

This module establishes the bipartite edge-covering theory for exact asymptotic conversion
of binary quantum statistical experiments through a finite direct-sum quantum memory
`⨁_{ℓ=1}^K M_{d_ℓ}(ℂ)`:

1. **Direct-Sum Quantum Memory Channels (`BlockDiagChannel`)**:
   Operator-algebraic encoding-decoding decomposition `Φ = ∑_{ℓ=1}^K D_ℓ ∘ E_ℓ` on
   `BlockDiagIdx d = Σ ℓ : Fin K, Fin (d ℓ)` (`L = ∑_ℓ d_ℓ`), with canonical partial
   isometries `blockEmbed`, block-diagonal total encoding `encTotal : CPTPMap` realizing
   `Matrix.blockDiagonal'`, total decoding `decTotal : CPTPMap`, and composite channel
   `toCPTPMap : CPTPMap`.
2. **Same-Block Disjoint-Support Exclusion and Dimension-Sum Bound**:
   If the output pair `(C_out, D_out)` has disjoint ranges (`range(C_out) ∩ range(D_out) = ⊥`),
   then on every block `ℓ` the intermediate pair `(ρ_ℓ, σ_ℓ)` also has disjoint ranges,
   forcing the positive-spectrum cardinalities to satisfy `|I_ℓ| + |J_ℓ| ≤ d_ℓ`,
   intra-block active edges `|I_ℓ| * |J_ℓ| ≤ d_ℓ^2 / 4`, and total edges
   `∑_ℓ |I_ℓ| * |J_ℓ| ≤ ∑_ℓ d_ℓ^2 / 4`.
3. **Necessity Spectral Transfer Inequality**:
   Any exact `n → m` (`r_n = m / n`) conversion of non-orthogonal experiments `X → Y`
   (with `Y` having disjoint supports) through `⨁_{ℓ=1}^K M_{d_ℓ}(ℂ)` induces same-block
   positive-spectrum sets `(I_ℓ, J_ℓ)` with `|I_ℓ| + |J_ℓ| ≤ d_ℓ` and non-negative costs
   `(a_{ℓ,i}, b_{ℓ,j})` such that for all `x, y ≥ 0`,
   `U_{X,n}(x, y) ≥ min_{(ℓ,i,j) ∈ E} H_{a_{ℓ,i}, b_{ℓ,j}, r_n}(x, y) - 4 log L / n`.
4. **Bounded-Box Truncation Invariance, `λ`-Scaling Strict Positive Margin, and Single-Qubit
   Pure-Endpoint Reduction**:
   * Checking `U_X(x, y) ≥ min_e H_e(x, y)` over all `x, y ≥ 0` is equivalent to checking it
     on the compact box `[0, H_{X_0}] × [0, H_{X_1}]`, with `U_X(H_{X_0}, H_{X_1}) = g_X(0, 0)`.
   * Scaling `(r, a_e, b_e) ↦ (λ r, λ a_e, λ b_e)` for `λ ∈ (0, 1)` yields a uniform strict
     positive margin `(1 - λ) g_X(0, 0) > 0` across all `x, y ≥ 0`.
   * For a single qubit (`d = 2`, `|I| + |J| ≤ 2` with zero-minimum-cost normalization),
     the covering criterion reduces exactly to `r ≤ g_X(0, 0) / g_Y(1, 1)`.
-/

noncomputable section

namespace BlockDiagMemory

open Matrix BigOperators ComplexConjugate
open scoped MatrixOrder ComplexOrder

/-! ## 1. Direct-Sum Index Space, Partial Isometries, and Block-Diagonal Channels -/

/-- Index type `Σ ℓ : Fin K, Fin (d ℓ)` of the direct-sum matrix algebra `⨁_{ℓ=1}^K M_{d_ℓ}(ℂ)`. -/
abbrev BlockDiagIdx {K : ℕ} (d : Fin K → ℕ) : Type :=
  Σ ℓ : Fin K, Fin (d ℓ)

/-- Total Hilbert-space dimension `L = ∑_{ℓ=1}^K d_ℓ` of the direct-sum quantum memory. -/
def totalBlockDim {K : ℕ} (d : Fin K → ℕ) : ℕ :=
  ∑ ℓ : Fin K, d ℓ

lemma card_blockDiagIdx {K : ℕ} (d : Fin K → ℕ) :
    Fintype.card (BlockDiagIdx d) = totalBlockDim d := by
  simp [BlockDiagIdx, totalBlockDim]

/-- Canonical partial isometry embedding the `ℓ`-th block `ℂ^{d_ℓ}` into `ℂ^L`. -/
def blockEmbed {K : ℕ} (d : Fin K → ℕ) (ℓ : Fin K) :
    Matrix (BlockDiagIdx d) (Fin (d ℓ)) ℂ :=
  Matrix.of fun p i => if p = ⟨ℓ, i⟩ then 1 else 0

lemma blockEmbed_apply {K : ℕ} (d : Fin K → ℕ) (ℓ : Fin K)
    (p : BlockDiagIdx d) (i : Fin (d ℓ)) :
    blockEmbed d ℓ p i = if p = ⟨ℓ, i⟩ then 1 else 0 := rfl

lemma blockEmbed_conjTranspose_mul_self {K : ℕ} (d : Fin K → ℕ) (ℓ : Fin K) :
    (blockEmbed d ℓ)ᴴ * blockEmbed d ℓ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, blockEmbed_apply]
  rw [Finset.sum_eq_single (⟨ℓ, i⟩ : BlockDiagIdx d)]
  · simp only [↓reduceIte, star_one, one_mul, Sigma.mk.inj_iff, true_and]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro p _ hp
    simp [hp]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

lemma blockEmbed_conjTranspose_mul_of_ne {K : ℕ} (d : Fin K → ℕ)
    {ℓ ℓ' : Fin K} (hne : ℓ ≠ ℓ') :
    (blockEmbed d ℓ)ᴴ * blockEmbed d ℓ' = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [Matrix.conjTranspose_apply, blockEmbed_apply]
  by_cases hp : p = ⟨ℓ, i⟩
  · subst hp
    have hne' : (⟨ℓ, i⟩ : BlockDiagIdx d) ≠ ⟨ℓ', j⟩ := fun h => hne (congr_arg Sigma.fst h)
    simp [hne']
  · simp [hp]

lemma sum_blockEmbed_mul_conjTranspose {K : ℕ} (d : Fin K → ℕ) :
    ∑ ℓ : Fin K, blockEmbed d ℓ * (blockEmbed d ℓ)ᴴ = 1 := by
  ext ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockEmbed_apply]
  rw [Finset.sum_eq_single ℓ₁]
  · rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, one_mul]
      by_cases hpq : (⟨ℓ₁, i₁⟩ : BlockDiagIdx d) = ⟨ℓ₂, i₂⟩
      · rw [hpq]; simp
      · have hqp : (⟨ℓ₂, i₂⟩ : BlockDiagIdx d) ≠ ⟨ℓ₁, i₁⟩ := Ne.symm hpq
        simp [hpq, hqp]
    · intro i _ hi
      have hne : (⟨ℓ₁, i₁⟩ : BlockDiagIdx d) ≠ ⟨ℓ₁, i⟩ := by simp [hi.symm]
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · intro ℓ _ hℓ
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (⟨ℓ₁, i₁⟩ : BlockDiagIdx d) ≠ ⟨ℓ, i⟩ := fun h => hℓ (congr_arg Sigma.fst h).symm
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

lemma sum_blockEmbed_conj_eq_blockDiagonal' {K : ℕ} (d : Fin K → ℕ)
    (M : ∀ ℓ : Fin K, Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℂ) :
    ∑ ℓ : Fin K, blockEmbed d ℓ * M ℓ * (blockEmbed d ℓ)ᴴ = Matrix.blockDiagonal' M := by
  ext ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩
  rw [Matrix.sum_apply, Matrix.blockDiagonal'_apply]
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    simp only [↓reduceDIte, cast_eq]
    rw [Finset.sum_eq_single ℓ₁]
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockEmbed_apply]
      rw [Finset.sum_eq_single i₂]
      · simp only [↓reduceIte, star_one, mul_one]
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro k _ hk
          have hne : (⟨ℓ₁, i₁⟩ : BlockDiagIdx d) ≠ ⟨ℓ₁, k⟩ := by simp [hk.symm]
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro k _ hk
        have hne : (⟨ℓ₁, i₂⟩ : BlockDiagIdx d) ≠ ⟨ℓ₁, k⟩ := by simp [hk.symm]
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro ℓ _ hne
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockEmbed_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne' : (⟨ℓ₁, i₂⟩ : BlockDiagIdx d) ≠ ⟨ℓ, k⟩ := fun h => hne (congr_arg Sigma.fst h).symm
      simp [hne']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hℓ, ↓reduceDIte]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockEmbed_apply]
    by_cases hℓ2 : ℓ₂ = ℓ
    · subst hℓ2
      refine Finset.sum_eq_zero fun k _ => ?_
      have : (∑ m : Fin (d ℓ₂),
          (if (⟨ℓ₁, i₁⟩ : BlockDiagIdx d) = ⟨ℓ₂, m⟩ then (1 : ℂ) else 0) * M ℓ₂ m k) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have hne' : (⟨ℓ₁, i₁⟩ : BlockDiagIdx d) ≠ ⟨ℓ₂, m⟩ := fun h => hℓ (congr_arg Sigma.fst h)
        simp [hne']
      rw [this, zero_mul]
    · refine Finset.sum_eq_zero fun k _ => ?_
      have hne' : (⟨ℓ₂, i₂⟩ : BlockDiagIdx d) ≠ ⟨ℓ, k⟩ := fun h => hℓ2 (congr_arg Sigma.fst h)
      simp [hne']

/-- A quantum channel `Φ = ∑_{ℓ=1}^K D_ℓ ∘ E_ℓ` mediated by the direct-sum quantum memory
`⨁_{ℓ=1}^K M_{d_ℓ}(ℂ)`:
* `enc ℓ` is a completely positive encoding instrument block `M_{idx₁} → M_{d_ℓ}` satisfying
  `∑_ℓ E_ℓ†(I_{d_ℓ}) = I_{idx₁}`;
* `dec ℓ` is a trace-preserving completely positive decoding channel `M_{d_ℓ} → M_{idx₂}`. -/
structure BlockDiagChannel (idx₁ idx₂ : Type*) [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] (K : ℕ) (d : Fin K → ℕ) where
  enc : ∀ ℓ : Fin K, CPMap idx₁ (Fin (d ℓ))
  enc_trace_preserving : ∑ ℓ : Fin K, (enc ℓ).krausSum = 1
  dec : ∀ ℓ : Fin K, CPTPMap (Fin (d ℓ)) idx₂

namespace BlockDiagChannel

variable {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
  [Fintype idx₂] [DecidableEq idx₂] {K : ℕ} {d : Fin K → ℕ}

/-- Action of a block-diagonal mediated channel `Φ(X) = ∑_{ℓ=1}^K D_ℓ(E_ℓ(X))`. -/
def apply (Φ : BlockDiagChannel idx₁ idx₂ K d) (X : Matrix idx₁ idx₁ ℂ) :
    Matrix idx₂ idx₂ ℂ :=
  ∑ ℓ : Fin K, (Φ.dec ℓ).apply ((Φ.enc ℓ).apply X)

/-- Total CPTP encoding channel `X ↦ ⨁_{ℓ=1}^K E_ℓ(X)` into `Matrix (BlockDiagIdx d) (BlockDiagIdx d) ℂ`. -/
def encTotal (Φ : BlockDiagChannel idx₁ idx₂ K d) :
    CPTPMap idx₁ (BlockDiagIdx d) where
  krausLen := Fintype.card (Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen)
  kraus := fun r =>
    let p := (Fintype.equivFin (Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen)).symm r
    blockEmbed d p.1 * (Φ.enc p.1).kraus p.2
  trace_preserving := by
    let e := Fintype.equivFin (Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen)
    change (∑ r : Fin (Fintype.card (Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen)),
      (blockEmbed d (e.symm r).1 * (Φ.enc (e.symm r).1).kraus (e.symm r).2)ᴴ *
      (blockEmbed d (e.symm r).1 * (Φ.enc (e.symm r).1).kraus (e.symm r).2)) = 1
    rw [← e.sum_comp]
    have hsimp : (∑ x : Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen,
        (blockEmbed d (e.symm (e x)).1 * (Φ.enc (e.symm (e x)).1).kraus (e.symm (e x)).2)ᴴ *
        (blockEmbed d (e.symm (e x)).1 * (Φ.enc (e.symm (e x)).1).kraus (e.symm (e x)).2)) =
        ∑ x : Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen,
          ((Φ.enc x.1).kraus x.2)ᴴ * (Φ.enc x.1).kraus x.2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [e.symm_apply_apply x, Matrix.conjTranspose_mul]
      calc (((Φ.enc x.1).kraus x.2)ᴴ * (blockEmbed d x.1)ᴴ) *
            (blockEmbed d x.1 * (Φ.enc x.1).kraus x.2)
          = ((Φ.enc x.1).kraus x.2)ᴴ * ((blockEmbed d x.1)ᴴ * blockEmbed d x.1) *
              (Φ.enc x.1).kraus x.2 := by simp only [Matrix.mul_assoc]
        _ = ((Φ.enc x.1).kraus x.2)ᴴ * (Φ.enc x.1).kraus x.2 := by
            rw [blockEmbed_conjTranspose_mul_self, Matrix.mul_one]
    rw [hsimp, Fintype.sum_sigma]
    exact Φ.enc_trace_preserving

lemma encTotal_apply (Φ : BlockDiagChannel idx₁ idx₂ K d) (X : Matrix idx₁ idx₁ ℂ) :
    Φ.encTotal.apply X =
      ∑ ℓ : Fin K, blockEmbed d ℓ * (Φ.enc ℓ).apply X * (blockEmbed d ℓ)ᴴ := by
  let e := Fintype.equivFin (Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen)
  change (∑ r : Fin (Fintype.card (Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen)),
    (blockEmbed d (e.symm r).1 * (Φ.enc (e.symm r).1).kraus (e.symm r).2) * X *
    (blockEmbed d (e.symm r).1 * (Φ.enc (e.symm r).1).kraus (e.symm r).2)ᴴ) = _
  rw [← e.sum_comp]
  have hsimp : (∑ x : Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen,
      (blockEmbed d (e.symm (e x)).1 * (Φ.enc (e.symm (e x)).1).kraus (e.symm (e x)).2) * X *
      (blockEmbed d (e.symm (e x)).1 * (Φ.enc (e.symm (e x)).1).kraus (e.symm (e x)).2)ᴴ) =
      ∑ x : Σ ℓ : Fin K, Fin (Φ.enc ℓ).krausLen,
        blockEmbed d x.1 * ((Φ.enc x.1).kraus x.2 * X * ((Φ.enc x.1).kraus x.2)ᴴ) *
          (blockEmbed d x.1)ᴴ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [e.symm_apply_apply x, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hsimp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  unfold CPMap.apply
  rw [Matrix.mul_sum, Matrix.sum_mul]

lemma encTotal_apply_eq_blockDiagonal' (Φ : BlockDiagChannel idx₁ idx₂ K d)
    (X : Matrix idx₁ idx₁ ℂ) :
    Φ.encTotal.apply X = Matrix.blockDiagonal' (fun ℓ => (Φ.enc ℓ).apply X) := by
  rw [Φ.encTotal_apply X, sum_blockEmbed_conj_eq_blockDiagonal']

/-- Total CPTP decoding channel `Z ↦ ∑_{ℓ=1}^K D_ℓ(V_ℓᴴ Z V_ℓ)` from `Matrix (BlockDiagIdx d) (BlockDiagIdx d) ℂ`. -/
def decTotal (Φ : BlockDiagChannel idx₁ idx₂ K d) :
    CPTPMap (BlockDiagIdx d) idx₂ where
  krausLen := Fintype.card (Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen)
  kraus := fun r =>
    let p := (Fintype.equivFin (Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen)).symm r
    (Φ.dec p.1).kraus p.2 * (blockEmbed d p.1)ᴴ
  trace_preserving := by
    let e := Fintype.equivFin (Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen)
    change (∑ r : Fin (Fintype.card (Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen)),
      ((Φ.dec (e.symm r).1).kraus (e.symm r).2 * (blockEmbed d (e.symm r).1)ᴴ)ᴴ *
      ((Φ.dec (e.symm r).1).kraus (e.symm r).2 * (blockEmbed d (e.symm r).1)ᴴ)) = 1
    rw [← e.sum_comp]
    have hsimp : (∑ x : Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen,
        ((Φ.dec (e.symm (e x)).1).kraus (e.symm (e x)).2 * (blockEmbed d (e.symm (e x)).1)ᴴ)ᴴ *
        ((Φ.dec (e.symm (e x)).1).kraus (e.symm (e x)).2 * (blockEmbed d (e.symm (e x)).1)ᴴ)) =
        ∑ x : Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen,
          blockEmbed d x.1 * (((Φ.dec x.1).kraus x.2)ᴴ * (Φ.dec x.1).kraus x.2) *
            (blockEmbed d x.1)ᴴ := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [e.symm_apply_apply x, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hsimp, Fintype.sum_sigma]
    have hsum_ℓ : ∀ ℓ : Fin K,
        (∑ s : Fin (Φ.dec ℓ).krausLen,
          blockEmbed d ℓ * (((Φ.dec ℓ).kraus s)ᴴ * (Φ.dec ℓ).kraus s) * (blockEmbed d ℓ)ᴴ) =
        blockEmbed d ℓ * (blockEmbed d ℓ)ᴴ := by
      intro ℓ
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, (Φ.dec ℓ).trace_preserving, Matrix.mul_one]
    simp_rw [hsum_ℓ]
    exact sum_blockEmbed_mul_conjTranspose d

lemma decTotal_apply (Φ : BlockDiagChannel idx₁ idx₂ K d)
    (Z : Matrix (BlockDiagIdx d) (BlockDiagIdx d) ℂ) :
    Φ.decTotal.apply Z =
      ∑ ℓ : Fin K, (Φ.dec ℓ).apply ((blockEmbed d ℓ)ᴴ * Z * blockEmbed d ℓ) := by
  let e := Fintype.equivFin (Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen)
  change (∑ r : Fin (Fintype.card (Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen)),
    ((Φ.dec (e.symm r).1).kraus (e.symm r).2 * (blockEmbed d (e.symm r).1)ᴴ) * Z *
    ((Φ.dec (e.symm r).1).kraus (e.symm r).2 * (blockEmbed d (e.symm r).1)ᴴ)ᴴ) = _
  rw [← e.sum_comp]
  have hsimp : (∑ x : Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen,
      ((Φ.dec (e.symm (e x)).1).kraus (e.symm (e x)).2 * (blockEmbed d (e.symm (e x)).1)ᴴ) * Z *
      ((Φ.dec (e.symm (e x)).1).kraus (e.symm (e x)).2 * (blockEmbed d (e.symm (e x)).1)ᴴ)ᴴ) =
      ∑ x : Σ ℓ : Fin K, Fin (Φ.dec ℓ).krausLen,
        (Φ.dec x.1).kraus x.2 * ((blockEmbed d x.1)ᴴ * Z * blockEmbed d x.1) *
          ((Φ.dec x.1).kraus x.2)ᴴ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [e.symm_apply_apply x, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hsimp, Fintype.sum_sigma]
  rfl

/-- Bundled composite `CPTPMap` `decTotal ∘ encTotal` of a block-diagonal mediated channel. -/
def toCPTPMap (Φ : BlockDiagChannel idx₁ idx₂ K d) : CPTPMap idx₁ idx₂ :=
  Φ.decTotal.comp Φ.encTotal

lemma toCPTPMap_apply (Φ : BlockDiagChannel idx₁ idx₂ K d) (X : Matrix idx₁ idx₁ ℂ) :
    Φ.toCPTPMap.apply X = Φ.apply X := by
  rw [toCPTPMap, CPTPMap.comp_apply, decTotal_apply, encTotal_apply]
  unfold apply
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_eq_single ℓ]
  · calc (blockEmbed d ℓ)ᴴ * (blockEmbed d ℓ * (Φ.enc ℓ).apply X * (blockEmbed d ℓ)ᴴ) *
          blockEmbed d ℓ
        = ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ) * (Φ.enc ℓ).apply X *
            ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ) := by simp only [Matrix.mul_assoc]
      _ = (Φ.enc ℓ).apply X := by
          rw [blockEmbed_conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
  · intro ℓ' _ hne
    have h0 : (blockEmbed d ℓ)ᴴ * blockEmbed d ℓ' = 0 :=
      blockEmbed_conjTranspose_mul_of_ne d (Ne.symm hne)
    calc (blockEmbed d ℓ)ᴴ * (blockEmbed d ℓ' * (Φ.enc ℓ').apply X * (blockEmbed d ℓ')ᴴ) *
          blockEmbed d ℓ
        = ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ') * (Φ.enc ℓ').apply X *
            ((blockEmbed d ℓ')ᴴ * blockEmbed d ℓ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma block_le_apply_of_posSemidef (Φ : BlockDiagChannel idx₁ idx₂ K d)
    {X : Matrix idx₁ idx₁ ℂ} (hX : X.PosSemidef) (ℓ : Fin K) :
    LoewnerLE ((Φ.dec ℓ).apply ((Φ.enc ℓ).apply X)) (Φ.apply X) := by
  rw [LoewnerLE, apply]
  rw [← Finset.add_sum_erase Finset.univ (fun k => (Φ.dec k).apply ((Φ.enc k).apply X))
    (Finset.mem_univ ℓ), add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun k _ =>
    (Φ.dec k).apply_posSemidef ((Φ.enc k).apply_posSemidef hX)

end BlockDiagChannel

/-! ## 2. Same-Block Disjoint-Support Exclusion and Dimension-Sum Theorem -/

/-- Set of spectral indices with strictly positive eigenvalues of a positive semidefinite matrix. -/
def posEigenSet {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) : Finset idx :=
  Finset.univ.filter (fun i : idx => 0 < hM.isHermitian.eigenvalues i)

lemma card_posEigenSet_le_finrank_range {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (hM : M.PosSemidef) :
    (posEigenSet M hM).card ≤ Module.finrank ℂ ↥(LinearMap.range M.mulVecLin) := by
  let I := posEigenSet M hM
  let v : I → (idx → ℂ) := fun i => (hM.isHermitian.eigenvectorBasis i.1).ofLp
  have hv_mem : ∀ i : I, v i ∈ LinearMap.range M.mulVecLin := by
    intro i
    have hpos : 0 < hM.isHermitian.eigenvalues i.1 := (Finset.mem_filter.mp i.2).2
    let lam := hM.isHermitian.eigenvalues i.1
    refine ⟨(((lam⁻¹ : ℝ) : ℂ)) • v i, ?_⟩
    change M *ᵥ ((((lam⁻¹ : ℝ) : ℂ)) • v i) = v i
    rw [Matrix.mulVec_smul]
    have heig := hM.isHermitian.mulVec_eigenvectorBasis i.1
    change (((lam⁻¹ : ℝ) : ℂ)) • (M *ᵥ (hM.isHermitian.eigenvectorBasis i.1).ofLp) = v i
    rw [heig]
    ext k
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, v, lam]
    have hcancel : (((hM.isHermitian.eigenvalues i.1)⁻¹ : ℝ) : ℂ) *
        ((hM.isHermitian.eigenvalues i.1 : ℝ) : ℂ) = 1 := by
      norm_cast
      exact inv_mul_cancel₀ hpos.ne'
    rw [← mul_assoc, hcancel, one_mul]
  let vSub : I → ↥(LinearMap.range M.mulVecLin) := fun i => ⟨v i, hv_mem i⟩
  have hv_orth : ∀ i j : I, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp hM.isHermitian.eigenvectorBasis.orthonormal i.1 j.1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    have hinj : (i.1 = j.1) ↔ (i = j) := Subtype.ext_iff.symm
    simpa [v, hinj] using h
  have hli : LinearIndependent ℂ vSub := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_val : ∑ i : I, c i • v i = 0 := by
      have := congr_arg Subtype.val hc
      simpa [vSub] using this
    intro i₀
    have hdot : star (v i₀) ⬝ᵥ (∑ i : I, c i • v i) = 0 := by
      rw [hc_val, dotProduct_zero]
    rw [dotProduct_sum] at hdot
    simp only [dotProduct_smul, hv_orth, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
    exact hdot
  have hcard : Fintype.card I = I.card := Fintype.card_coe I
  rw [← hcard]
  exact hli.fintype_card_le_finrank

/-- If two positive semidefinite matrices `M, N` on `Fin d₀` have disjoint ranges
`range(M) ∩ range(N) = ⊥`, then the sum of their positive-eigenvalue counts is at most `d₀`. -/
theorem posEigenSet_card_add_le_of_disjoint_range {d₀ : ℕ}
    {M N : Matrix (Fin d₀) (Fin d₀) ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hdisj : LinearMap.range M.mulVecLin ⊓ LinearMap.range N.mulVecLin = ⊥) :
    (posEigenSet M hM).card + (posEigenSet N hN).card ≤ d₀ := by
  have h1 := card_posEigenSet_le_finrank_range M hM
  have h2 := card_posEigenSet_le_finrank_range N hN
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (LinearMap.range N.mulVecLin)
  rw [hdisj, finrank_bot, add_zero] at hsum
  have hsup : Module.finrank ℂ ↥(LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin) ≤ d₀ := by
    have hle := Submodule.finrank_le (LinearMap.range M.mulVecLin ⊔ LinearMap.range N.mulVecLin)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  omega

lemma nat_mul_le_sq_div_four {a b d₀ : ℕ} (h : a + b ≤ d₀) :
    a * b ≤ d₀ ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
  have h1 : a * b * 4 ≤ (a + b) ^ 2 := by
    have hz : ((a : ℤ) * (b : ℤ) * 4) ≤ ((a : ℤ) + (b : ℤ)) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    exact_mod_cast hz
  have h2 : (a + b) ^ 2 ≤ d₀ ^ 2 := Nat.pow_le_pow_left h 2
  exact le_trans h1 h2

/-- **Same-Block Disjoint-Support Exclusion Theorem**:
If `Φ = ∑_ℓ D_ℓ ∘ E_ℓ` maps PSD operators `A, B` to output operators `Φ(A), Φ(B)` with
disjoint ranges (`range(Φ(A)) ∩ range(Φ(B)) = ⊥`), then on every block `ℓ`, the intermediate
pair `(ρ_ℓ, σ_ℓ) = (E_ℓ(A), E_ℓ(B))` also has disjoint ranges. -/
theorem same_block_disjoint_support {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {K : ℕ} {d : Fin K → ℕ}
    (Φ : BlockDiagChannel idx₁ idx₂ K d)
    {A B : Matrix idx₁ idx₁ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdisj : LinearMap.range (Φ.apply A).mulVecLin ⊓
      LinearMap.range (Φ.apply B).mulVecLin = ⊥)
    (ℓ : Fin K) :
    LinearMap.range ((Φ.enc ℓ).apply A).mulVecLin ⊓
      LinearMap.range ((Φ.enc ℓ).apply B).mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  by_contra hu_ne
  have hρ_psd : ((Φ.enc ℓ).apply A).PosSemidef := (Φ.enc ℓ).apply_posSemidef hA
  have hσ_psd : ((Φ.enc ℓ).apply B).PosSemidef := (Φ.enc ℓ).apply_posSemidef hB
  obtain ⟨c₁, hc₁_pos, hle₁⟩ := exists_pos_smul_vecProj_le_of_mem_range hρ_psd hu.1 hu_ne
  obtain ⟨c₂, hc₂_pos, hle₂⟩ := exists_pos_smul_vecProj_le_of_mem_range hσ_psd hu.2 hu_ne
  let W := (Φ.dec ℓ).apply (vecProj u)
  have hW_psd : W.PosSemidef := (Φ.dec ℓ).apply_posSemidef (vecProj_posSemidef u)
  have hW_tr_pos : 0 < W.trace.re := by
    dsimp only [W]
    rw [(Φ.dec ℓ).apply_trace, vecProj_trace, Complex.re_sum]
    simp only [Complex.ofReal_re]
    have hne0 : star u ⬝ᵥ u ≠ 0 := (star_dotProduct_self_eq_zero_iff u).not.mpr hu_ne
    rw [star_dotProduct_self_eq_sum_norm_sq] at hne0
    have hsum_ne : ∑ i : Fin (d ℓ), ‖u i‖ ^ 2 ≠ 0 := by
      intro h0; apply hne0; exact_mod_cast h0
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hsum_ne)
  have hsum_ev : ∑ j : idx₂, hW_psd.isHermitian.eigenvalues j = W.trace.re := by
    rw [hW_psd.isHermitian.trace_eq_sum_eigenvalues]; simp
  obtain ⟨j₀, _, hj₀_pos⟩ : ∃ j₀ ∈ (Finset.univ : Finset idx₂),
      0 < hW_psd.isHermitian.eigenvalues j₀ := by
    by_contra hall
    have hle0 : ∑ j : idx₂, hW_psd.isHermitian.eigenvalues j ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => ?_
      by_contra hgt
      exact hall ⟨j, hj, not_le.mp hgt⟩
    linarith
  let w : idx₂ → ℂ := (hW_psd.isHermitian.eigenvectorBasis j₀).ofLp
  have hw_norm : star w ⬝ᵥ w = 1 := by
    have h := orthonormal_iff_ite.mp hW_psd.isHermitian.eigenvectorBasis.orthonormal j₀ j₀
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa [w] using h
  have hw_ne : w ≠ 0 := by
    intro hw0; simp [hw0] at hw_norm
  have hw_mem_W : w ∈ LinearMap.range W.mulVecLin := by
    let lam := hW_psd.isHermitian.eigenvalues j₀
    refine ⟨(((lam⁻¹ : ℝ) : ℂ)) • w, ?_⟩
    change W *ᵥ ((((lam⁻¹ : ℝ) : ℂ)) • w) = w
    rw [Matrix.mulVec_smul]
    have heig := hW_psd.isHermitian.mulVec_eigenvectorBasis j₀
    change (((lam⁻¹ : ℝ) : ℂ)) • (W *ᵥ (hW_psd.isHermitian.eigenvectorBasis j₀).ofLp) = w
    rw [heig]
    ext k
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, w, lam]
    have hcancel : (((hW_psd.isHermitian.eigenvalues j₀)⁻¹ : ℝ) : ℂ) *
        ((hW_psd.isHermitian.eigenvalues j₀ : ℝ) : ℂ) = 1 := by
      norm_cast; exact inv_mul_cancel₀ hj₀_pos.ne'
    rw [← mul_assoc, hcancel, one_mul]
  obtain ⟨c₀, hc₀_pos, hW_dom⟩ := exists_pos_smul_vecProj_le_of_mem_range hW_psd hw_mem_W hw_ne
  have hC_psd : (Φ.apply A).PosSemidef := by
    rw [← Φ.toCPTPMap_apply]; exact Φ.toCPTPMap.apply_posSemidef hA
  have hD_psd : (Φ.apply B).PosSemidef := by
    rw [← Φ.toCPTPMap_apply]; exact Φ.toCPTPMap.apply_posSemidef hB
  have hw_in_C : w ∈ LinearMap.range (Φ.apply A).mulVecLin := by
    have h1 : LoewnerLE (((c₁ * c₀ : ℝ) : ℂ) • vecProj w) ((c₁ : ℂ) • W) := by
      have := loewnerLE_smul_of_nonneg (le_of_lt hc₁_pos) hW_dom
      rwa [smul_smul, ← Complex.ofReal_mul] at this
    have h2 : LoewnerLE ((c₁ : ℂ) • W) ((Φ.dec ℓ).apply ((Φ.enc ℓ).apply A)) := by
      have := (Φ.dec ℓ).apply_loewnerLE hle₁
      rwa [(Φ.dec ℓ).apply_smul] at this
    have h3 := Φ.block_le_apply_of_posSemidef hA ℓ
    exact mem_range_of_pos_smul_vecProj_le hC_psd (mul_pos hc₁_pos hc₀_pos)
      (loewnerLE_trans h1 (loewnerLE_trans h2 h3))
  have hw_in_D : w ∈ LinearMap.range (Φ.apply B).mulVecLin := by
    have h1 : LoewnerLE (((c₂ * c₀ : ℝ) : ℂ) • vecProj w) ((c₂ : ℂ) • W) := by
      have := loewnerLE_smul_of_nonneg (le_of_lt hc₂_pos) hW_dom
      rwa [smul_smul, ← Complex.ofReal_mul] at this
    have h2 : LoewnerLE ((c₂ : ℂ) • W) ((Φ.dec ℓ).apply ((Φ.enc ℓ).apply B)) := by
      have := (Φ.dec ℓ).apply_loewnerLE hle₂
      rwa [(Φ.dec ℓ).apply_smul] at this
    have h3 := Φ.block_le_apply_of_posSemidef hB ℓ
    exact mem_range_of_pos_smul_vecProj_le hD_psd (mul_pos hc₂_pos hc₀_pos)
      (loewnerLE_trans h1 (loewnerLE_trans h2 h3))
  have hw_bot : w ∈ (⊥ : Submodule ℂ (idx₂ → ℂ)) := by
    rw [← hdisj]; exact ⟨hw_in_C, hw_in_D⟩
  exact hw_ne ((Submodule.mem_bot ℂ).mp hw_bot)

/-- **Same-Block Dimension-Sum and Total Active-Edge Bound**:
Under disjoint output supports, on every block `ℓ` the positive-spectrum index sets
`I_ℓ = posEigenSet (E_ℓ(A))` and `J_ℓ = posEigenSet (E_ℓ(B))` satisfy:
1. `|I_ℓ| + |J_ℓ| ≤ d_ℓ`;
2. `|I_ℓ| * |J_ℓ| ≤ d_ℓ^2 / 4`;
3. `∑_ℓ |I_ℓ| * |J_ℓ| ≤ ∑_ℓ d_ℓ^2 / 4`. -/
theorem same_block_posEigen_bounds {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {K : ℕ} {d : Fin K → ℕ}
    (Φ : BlockDiagChannel idx₁ idx₂ K d)
    {A B : Matrix idx₁ idx₁ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdisj : LinearMap.range (Φ.apply A).mulVecLin ⊓
      LinearMap.range (Φ.apply B).mulVecLin = ⊥) :
    (∀ ℓ : Fin K,
      (posEigenSet ((Φ.enc ℓ).apply A) ((Φ.enc ℓ).apply_posSemidef hA)).card +
      (posEigenSet ((Φ.enc ℓ).apply B) ((Φ.enc ℓ).apply_posSemidef hB)).card ≤ d ℓ) ∧
    (∀ ℓ : Fin K,
      (posEigenSet ((Φ.enc ℓ).apply A) ((Φ.enc ℓ).apply_posSemidef hA)).card *
      (posEigenSet ((Φ.enc ℓ).apply B) ((Φ.enc ℓ).apply_posSemidef hB)).card ≤ (d ℓ) ^ 2 / 4) ∧
    (∑ ℓ : Fin K,
      (posEigenSet ((Φ.enc ℓ).apply A) ((Φ.enc ℓ).apply_posSemidef hA)).card *
      (posEigenSet ((Φ.enc ℓ).apply B) ((Φ.enc ℓ).apply_posSemidef hB)).card ≤
      ∑ ℓ : Fin K, (d ℓ) ^ 2 / 4) := by
  have hsum : ∀ ℓ : Fin K,
      (posEigenSet ((Φ.enc ℓ).apply A) ((Φ.enc ℓ).apply_posSemidef hA)).card +
      (posEigenSet ((Φ.enc ℓ).apply B) ((Φ.enc ℓ).apply_posSemidef hB)).card ≤ d ℓ :=
    fun ℓ => posEigenSet_card_add_le_of_disjoint_range
      ((Φ.enc ℓ).apply_posSemidef hA) ((Φ.enc ℓ).apply_posSemidef hB)
      (same_block_disjoint_support Φ hA hB hdisj ℓ)
  have hprod : ∀ ℓ : Fin K,
      (posEigenSet ((Φ.enc ℓ).apply A) ((Φ.enc ℓ).apply_posSemidef hA)).card *
      (posEigenSet ((Φ.enc ℓ).apply B) ((Φ.enc ℓ).apply_posSemidef hB)).card ≤ (d ℓ) ^ 2 / 4 :=
    fun ℓ => nat_mul_le_sq_div_four (hsum ℓ)
  exact ⟨hsum, hprod, Finset.sum_le_sum fun ℓ _ => hprod ℓ⟩

/-! ## 3. Necessity Spectral Transfer Inequality for Exact `n → m` Conversion -/

private lemma sum_vecProj_eigenvectorBasis {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.IsHermitian) :
    ∑ i : idx, vecProj (hM.eigenvectorBasis i).ofLp = 1 := by
  let U : Matrix idx idx ℂ := hM.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  ext a b
  rw [Matrix.sum_apply, ← hUU, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vecProj_apply, Matrix.conjTranspose_apply, U, hM.eigenvectorUnitary_apply]

private lemma herm_eq_sum_eigenvalues_vecProj {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.IsHermitian) :
    M = ∑ i : idx, ((hM.eigenvalues i : ℝ) : ℂ) • vecProj (hM.eigenvectorBasis i).ofLp := by
  have hspec := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hst : star (hM.eigenvectorUnitary : Matrix idx idx ℂ) =
      (hM.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := rfl
  rw [hst] at hspec
  conv_lhs => rw [hspec]
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, vecProj_apply, smul_eq_mul,
    hM.eigenvectorUnitary_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_apply]
  ring

private lemma eigenvalue_smul_vecProj_le_psd {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) (i : idx) :
    LoewnerLE (((hM.isHermitian.eigenvalues i : ℝ) : ℂ) •
      vecProj (hM.isHermitian.eigenvectorBasis i).ofLp) M := by
  have hM_eq := herm_eq_sum_eigenvalues_vecProj hM.isHermitian
  rw [LoewnerLE]
  nth_rw 1 [hM_eq]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k => ((hM.isHermitian.eigenvalues k : ℝ) : ℂ) •
      vecProj (hM.isHermitian.eigenvectorBasis k).ofLp)
    (Finset.mem_univ i), add_sub_cancel_left]
  refine Matrix.posSemidef_sum _ fun k _ => ?_
  exact (vecProj_posSemidef _).smul (by exact_mod_cast hM.eigenvalues_nonneg k)

private lemma finset_inf'_le_of_mem {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) {x : ι} (hx : x ∈ s) :
    s.inf' hs f ≤ f x := by
  have hproof : hs = ⟨x, hx⟩ := Subsingleton.elim _ _
  rw [hproof]
  exact Finset.inf'_le f hx

private lemma neg_inv_mul_ge_iff_le_neg_mul {m L u : ℝ} (hm : 0 < m) :
    u ≤ -(1 / m) * L ↔ L ≤ -m * u := by
  have h1 : -(1 / m) * L = -L / m := by ring
  rw [h1, le_div_iff₀ hm]
  constructor <;> intro h <;> linarith

private lemma neg_inv_mul_ge_sub_div {n L c M : ℝ} (hn : 0 < n) (h : L ≤ c + -n * M) :
    -(1 / n) * L ≥ M - c / n := by
  have hdiv : L / n ≤ (c + -n * M) / n := div_le_div_of_nonneg_right h (le_of_lt hn)
  have h1 : (c + -n * M) / n = c / n - M := by field_simp [hn.ne']; ring
  have h2 : -(1 / n) * L = -(L / n) := by ring
  rw [h1] at hdiv
  rw [h2]
  linarith

private lemma jointExponentFidelitySq_pos_and_le_exp {idx : Type*} [Fintype idx] [DecidableEq idx]
    {Z : BinaryExperiment idx} (hZ : Z.NonOrthogonal) {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    0 < jointExponentFidelitySq (tensorPowerMat Z.state0 k) (tensorPowerMat Z.state1 k)
        (Real.exp (k * x)) (Real.exp (k * y)) ∧
    jointExponentFidelitySq (tensorPowerMat Z.state0 k) (tensorPowerMat Z.state1 k)
        (Real.exp (k * x)) (Real.exp (k * y)) ≤
      Real.exp (-(k : ℝ) * experimentEnvelope Z x y) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hZk0 : IsQuantumState (tensorPowerMat Z.state0 k) := tensorPowerMat_isQuantumState Z.h0 k
  have hZk1 : IsQuantumState (tensorPowerMat Z.state1 k) := tensorPowerMat_isQuantumState Z.h1 k
  have hpos : 0 < jointExponentFidelitySq (tensorPowerMat Z.state0 k) (tensorPowerMat Z.state1 k)
      (Real.exp (k * x)) (Real.exp (k * y)) := by
    let s := min (1 : ℝ) (Real.exp (k * x))
    let t := min (1 : ℝ) (Real.exp (k * y))
    have hs_pos : 0 < s := lt_min zero_lt_one (Real.exp_pos _)
    have ht_pos : 0 < t := lt_min zero_lt_one (Real.exp_pos _)
    let P₀ := (s : ℂ) • tensorPowerMat Z.state0 k
    let Q₀ := (t : ℂ) • tensorPowerMat Z.state1 k
    have hP₀_psd : P₀.PosSemidef := hZk0.1.smul (by exact_mod_cast le_of_lt hs_pos)
    have hQ₀_psd : Q₀.PosSemidef := hZk1.1.smul (by exact_mod_cast le_of_lt ht_pos)
    have hP₀_le : LoewnerLE P₀ ((Real.exp (k * x) : ℂ) • tensorPowerMat Z.state0 k) := by
      rw [LoewnerLE, ← sub_smul]
      have : (0 : ℝ) ≤ Real.exp (k * x) - s := sub_nonneg.mpr (min_le_right _ _)
      exact hZk0.1.smul (by exact_mod_cast this)
    have hQ₀_le : LoewnerLE Q₀ ((Real.exp (k * y) : ℂ) • tensorPowerMat Z.state1 k) := by
      rw [LoewnerLE, ← sub_smul]
      have : (0 : ℝ) ≤ Real.exp (k * y) - t := sub_nonneg.mpr (min_le_right _ _)
      exact hZk1.1.smul (by exact_mod_cast this)
    have hP₀_tr : P₀.trace.re ≤ 1 := by
      dsimp only [P₀]; rw [Matrix.trace_smul, hZk0.2, smul_eq_mul, mul_one, Complex.ofReal_re]
      exact min_le_left _ _
    have hQ₀_tr : Q₀.trace.re ≤ 1 := by
      dsimp only [Q₀]; rw [Matrix.trace_smul, hZk1.2, smul_eq_mul, mul_one, Complex.ofReal_re]
      exact min_le_left _ _
    have htr_pos : 0 < (P₀ * Q₀).trace.re := by
      dsimp only [P₀, Q₀]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        tensorPowerMat_mul, tensorPowerMat_trace]
      have ⟨hre, him⟩ := nonOrthogonal_trace_re_pos hZ
      have hCeq : (Z.state0 * Z.state1).trace = (((Z.state0 * Z.state1).trace.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [hCeq, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      exact mul_pos (mul_pos hs_pos ht_pos) (pow_pos hre k)
    exact lt_of_lt_of_le (lt_of_lt_of_le htr_pos (rootFidelity_sq_ge_trace_mul hP₀_psd hQ₀_psd))
      (le_csSup (jointExponentFidelitySq_bddAbove _ _ _ _)
        ⟨P₀, Q₀, hP₀_psd, hP₀_le, hP₀_tr, hQ₀_psd, hQ₀_le, hQ₀_tr, rfl⟩)
  refine ⟨hpos, ?_⟩
  have hU_ge := finiteJointExponent_ge_experimentEnvelope hZ hk x y
  unfold finiteJointExponent at hU_ge
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr ((neg_inv_mul_ge_iff_le_neg_mul hk_pos).mp hU_ge)

/-- Single-edge inner-product transfer bound on a `d₀`-dimensional block: if `D` is a CPTP
decoding channel satisfying `D(ρ₀) ≤ C^{\otimes m}` and `D(σ₀) ≤ D^{\otimes m}`, and
`i, j : Fin d₀` have strictly positive eigenvalues in `ρ₀, σ₀` with costs
`a_val = -log λ_i / n`, `b_val = -log μ_j / n`, then
`‖⟨u_i, v_j⟩‖^2 ≤ exp(-n * r_n * U_Y(a_val/r_n, b_val/r_n))`. -/
private lemma blockDiag_edge_overlap_sq_le {idxY : Type*}
    [Fintype idxY] [DecidableEq idxY]
    {Y : BinaryExperiment idxY} (hY_non : Y.NonOrthogonal)
    {n m d₀ : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (D : CPTPMap (Fin d₀) (Fin m → idxY))
    {ρ₀ σ₀ : Matrix (Fin d₀) (Fin d₀) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hσ₀ : σ₀.PosSemidef)
    (hD0 : LoewnerLE (D.apply ρ₀) (tensorPowerMat Y.state0 m))
    (hD1 : LoewnerLE (D.apply σ₀) (tensorPowerMat Y.state1 m))
    (i j : Fin d₀)
    (hlam_pos : 0 < hρ₀.isHermitian.eigenvalues i)
    (hmu_pos : 0 < hσ₀.isHermitian.eigenvalues j) :
    let a_val := -Real.log (hρ₀.isHermitian.eigenvalues i) / (n : ℝ)
    let b_val := -Real.log (hσ₀.isHermitian.eigenvalues j) / (n : ℝ)
    let rn := (m : ℝ) / (n : ℝ)
    ‖star (hρ₀.isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
      (hσ₀.isHermitian.eigenvectorBasis j).ofLp‖ ^ 2 ≤
      Real.exp (-(n : ℝ) * (rn * experimentEnvelope Y (a_val / rn) (b_val / rn))) := by
  intro a_val b_val rn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have ha_eq : (m : ℝ) * (a_val / rn) = -Real.log (hρ₀.isHermitian.eigenvalues i) := by
    dsimp only [a_val, rn]; field_simp [hn_pos.ne', hm_pos.ne']
  have hb_eq : (m : ℝ) * (b_val / rn) = -Real.log (hσ₀.isHermitian.eigenvalues j) := by
    dsimp only [b_val, rn]; field_simp [hn_pos.ne', hm_pos.ne']
  let u := (hρ₀.isHermitian.eigenvectorBasis i).ofLp
  let v := (hσ₀.isHermitian.eigenvectorBasis j).ofLp
  let T := D.apply (vecProj u)
  let S := D.apply (vecProj v)
  have hT_psd : T.PosSemidef := D.apply_posSemidef (vecProj_posSemidef _)
  have hS_psd : S.PosSemidef := D.apply_posSemidef (vecProj_posSemidef _)
  have hT_tr : T.trace.re ≤ 1 := by
    dsimp only [T]
    rw [D.apply_trace, vecProj_trace, ← Complex.ofReal_sum,
      ← star_dotProduct_self_eq_sum_norm_sq]
    have h2 : star u ⬝ᵥ u = 1 := by
      have h := orthonormal_iff_ite.mp hρ₀.isHermitian.eigenvectorBasis.orthonormal i i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [u] using h
    rw [h2, Complex.one_re]
  have hS_tr : S.trace.re ≤ 1 := by
    dsimp only [S]
    rw [D.apply_trace, vecProj_trace, ← Complex.ofReal_sum,
      ← star_dotProduct_self_eq_sum_norm_sq]
    have h2 : star v ⬝ᵥ v = 1 := by
      have h := orthonormal_iff_ite.mp hσ₀.isHermitian.eigenvectorBasis.orthonormal j j
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [v] using h
    rw [h2, Complex.one_re]
  have hT_dom : LoewnerLE T ((Real.exp (m * (a_val / rn)) : ℂ) • tensorPowerMat Y.state0 m) := by
    have hexp_inv : Real.exp (m * (a_val / rn)) = (hρ₀.isHermitian.eigenvalues i)⁻¹ := by
      rw [ha_eq, Real.exp_neg, Real.exp_log hlam_pos]
    have h1 := eigenvalue_smul_vecProj_le_psd hρ₀ i
    have h2 := loewnerLE_smul_of_nonneg (le_of_lt (inv_pos.mpr hlam_pos)) h1
    rw [smul_smul] at h2
    have hcancel : (((hρ₀.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ) *
        ((hρ₀.isHermitian.eigenvalues i : ℝ) : ℂ) = 1 := by
      norm_cast; exact inv_mul_cancel₀ hlam_pos.ne'
    rw [hcancel, one_smul] at h2
    have h3 := D.apply_loewnerLE h2
    rw [D.apply_smul, ← hexp_inv] at h3
    have h4 := loewnerLE_smul_of_nonneg (le_of_lt (Real.exp_pos ((m : ℝ) * (a_val / rn)))) hD0
    exact loewnerLE_trans h3 h4
  have hS_dom : LoewnerLE S ((Real.exp (m * (b_val / rn)) : ℂ) • tensorPowerMat Y.state1 m) := by
    have hexp_inv : Real.exp (m * (b_val / rn)) = (hσ₀.isHermitian.eigenvalues j)⁻¹ := by
      rw [hb_eq, Real.exp_neg, Real.exp_log hmu_pos]
    have h1 := eigenvalue_smul_vecProj_le_psd hσ₀ j
    have h2 := loewnerLE_smul_of_nonneg (le_of_lt (inv_pos.mpr hmu_pos)) h1
    rw [smul_smul] at h2
    have hcancel : (((hσ₀.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ) *
        ((hσ₀.isHermitian.eigenvalues j : ℝ) : ℂ) = 1 := by
      norm_cast; exact inv_mul_cancel₀ hmu_pos.ne'
    rw [hcancel, one_smul] at h2
    have h3 := D.apply_loewnerLE h2
    rw [D.apply_smul, ← hexp_inv] at h3
    have h4 := loewnerLE_smul_of_nonneg (le_of_lt (Real.exp_pos ((m : ℝ) * (b_val / rn)))) hD1
    exact loewnerLE_trans h3 h4
  have hF_mono : ‖star u ⬝ᵥ v‖ ≤ rootFidelity T S := by
    rw [← rootFidelity_vecProj]
    exact rootFidelity_cptp_mono D (vecProj_posSemidef _) (vecProj_posSemidef _)
  obtain ⟨Fsq, hFsq_eq⟩ : ∃ Fsq : ℝ,
      Fsq = jointExponentFidelitySq (tensorPowerMat Y.state0 m) (tensorPowerMat Y.state1 m)
        (Real.exp (m * (a_val / rn))) (Real.exp (m * (b_val / rn))) := ⟨_, rfl⟩
  have hF_sq : ‖star u ⬝ᵥ v‖ ^ 2 ≤ Fsq := by
    rw [hFsq_eq]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hF_mono 2)
      (le_csSup (jointExponentFidelitySq_bddAbove _ _ _ _)
        ⟨T, S, hT_psd, hT_dom, hT_tr, hS_psd, hS_dom, hS_tr, rfl⟩)
  have hexp_F : Fsq ≤
      Real.exp (-(n : ℝ) * (rn * experimentEnvelope Y (a_val / rn) (b_val / rn))) := by
    rw [hFsq_eq]
    have h := (jointExponentFidelitySq_pos_and_le_exp hY_non hm (a_val / rn) (b_val / rn)).2
    have hnrn_scalar : -(m : ℝ) = -(n : ℝ) * rn := by
      dsimp only [rn]; field_simp [hn_pos.ne']
    rwa [hnrn_scalar, mul_assoc] at h
  exact le_trans hF_sq hexp_F

private lemma trace_mul_vecProj_mul_vecProj {Idx : Type*} [Fintype Idx]
    (ΨP ΨQ : Matrix Idx Idx ℂ) (e f : Idx → ℂ) :
    (ΨPᴴ * (vecProj e * vecProj f) * ΨQ).trace =
      (star e ⬝ᵥ f) * (star (ΨQᴴ *ᵥ f) ⬝ᵥ (ΨPᴴ *ᵥ e)) := by
  have h1 : vecProj e * vecProj f = (star e ⬝ᵥ f) • Matrix.vecMulVec e (star f) := by
    ext a c
    simp only [Matrix.mul_apply, vecProj_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

/-- Spectral decomposition upper bound on `rootFidelity P Q` through the total encoding
`Φ.encTotal : CPTPMap idx₁ (BlockDiagIdx d)` for subnormalized operators
`0 ≤ P ≤ exp(n x) • A₀`, `Tr(P) ≤ 1` and `0 ≤ Q ≤ exp(n y) • B₀`, `Tr(Q) ≤ 1`. -/
private lemma blockDiag_rootFidelity_le_edge_sum {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {K : ℕ} {d : Fin K → ℕ}
    (Φ : BlockDiagChannel idx₁ idx₂ K d)
    {A₀ B₀ : Matrix idx₁ idx₁ ℂ}
    (hρ : ∀ ℓ : Fin K, ((Φ.enc ℓ).apply A₀).PosSemidef)
    (hσ : ∀ ℓ : Fin K, ((Φ.enc ℓ).apply B₀).PosSemidef)
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (uY : ℝ → ℝ → ℝ) (rn : ℝ)
    (a b : ∀ ℓ : Fin K, Fin (d ℓ) → ℝ)
    (ha_def : ∀ ℓ (i : Fin (d ℓ)),
      i ∈ posEigenSet ((Φ.enc ℓ).apply A₀) (hρ ℓ) →
        a ℓ i = -Real.log ((hρ ℓ).isHermitian.eigenvalues i) / (n : ℝ))
    (hb_def : ∀ ℓ (j : Fin (d ℓ)),
      j ∈ posEigenSet ((Φ.enc ℓ).apply B₀) (hσ ℓ) →
        b ℓ j = -Real.log ((hσ ℓ).isHermitian.eigenvalues j) / (n : ℝ))
    (hedge_overlap : ∀ (ℓ : Fin K) (i j : Fin (d ℓ)),
      i ∈ posEigenSet ((Φ.enc ℓ).apply A₀) (hρ ℓ) →
      j ∈ posEigenSet ((Φ.enc ℓ).apply B₀) (hσ ℓ) →
      ‖star ((hρ ℓ).isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        ((hσ ℓ).isHermitian.eigenvectorBasis j).ofLp‖ ^ 2 ≤
        Real.exp (-(n : ℝ) * (rn * uY (a ℓ i / rn) (b ℓ j / rn))))
    (x y : ℝ) (P Q : Matrix idx₁ idx₁ ℂ)
    (hP : P.PosSemidef) (hPA : LoewnerLE P ((Real.exp (n * x) : ℂ) • A₀)) (hPtr : P.trace.re ≤ 1)
    (hQ : Q.PosSemidef) (hQB : LoewnerLE Q ((Real.exp (n * y) : ℂ) • B₀)) (hQtr : Q.trace.re ≤ 1) :
    rootFidelity P Q ≤
      ∑ e ∈ Finset.univ.sigma
          (fun ℓ : Fin K => posEigenSet ((Φ.enc ℓ).apply A₀) (hρ ℓ) ×ˢ
            posEigenSet ((Φ.enc ℓ).apply B₀) (hσ ℓ)),
        Real.exp (-(n : ℝ) *
          edgePenaltyKernel uY (a e.1 e.2.1) (b e.1 e.2.2) rn x y / 2) := by
  let I : ∀ ℓ : Fin K, Finset (Fin (d ℓ)) := fun ℓ => posEigenSet ((Φ.enc ℓ).apply A₀) (hρ ℓ)
  let J : ∀ ℓ : Fin K, Finset (Fin (d ℓ)) := fun ℓ => posEigenSet ((Φ.enc ℓ).apply B₀) (hσ ℓ)
  let E : Finset (Σ ℓ : Fin K, Fin (d ℓ) × Fin (d ℓ)) :=
    Finset.univ.sigma (fun ℓ => I ℓ ×ˢ J ℓ)
  obtain ⟨uVec, huVec⟩ : ∃ uVec : ∀ ℓ, Fin (d ℓ) → (Fin (d ℓ) → ℂ),
      uVec = fun ℓ i => ((hρ ℓ).isHermitian.eigenvectorBasis i).ofLp := ⟨_, rfl⟩
  obtain ⟨vVec, hvVec⟩ : ∃ vVec : ∀ ℓ, Fin (d ℓ) → (Fin (d ℓ) → ℂ),
      vVec = fun ℓ j => ((hσ ℓ).isHermitian.eigenvectorBasis j).ofLp := ⟨_, rfl⟩
  have huVec_app : ∀ ℓ i, uVec ℓ i = ((hρ ℓ).isHermitian.eigenvectorBasis i).ofLp := by
    intro ℓ i; rw [huVec]
  have hvVec_app : ∀ ℓ j, vVec ℓ j = ((hσ ℓ).isHermitian.eigenvectorBasis j).ofLp := by
    intro ℓ j; rw [hvVec]
  let eVec : BlockDiagIdx d → (BlockDiagIdx d → ℂ) :=
    fun p => blockEmbed d p.1 *ᵥ uVec p.1 p.2
  let fVec : BlockDiagIdx d → (BlockDiagIdx d → ℂ) :=
    fun q => blockEmbed d q.1 *ᵥ vVec q.1 q.2
  have hvecProj_embed : ∀ (ℓ : Fin K) (u : Fin (d ℓ) → ℂ),
      vecProj (blockEmbed d ℓ *ᵥ u) = blockEmbed d ℓ * vecProj u * (blockEmbed d ℓ)ᴴ := by
    intro ℓ u
    ext p q
    simp only [vecProj_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum_eVec : ∑ p : BlockDiagIdx d, vecProj (eVec p) = 1 := by
    rw [Fintype.sum_sigma]
    have hblock : ∀ ℓ : Fin K, ∑ i : Fin (d ℓ), vecProj (eVec ⟨ℓ, i⟩) =
        blockEmbed d ℓ * (blockEmbed d ℓ)ᴴ := by
      intro ℓ
      dsimp only [eVec]
      simp_rw [huVec_app, hvecProj_embed, ← Matrix.sum_mul, ← Matrix.mul_sum,
        sum_vecProj_eigenvectorBasis (hρ ℓ).isHermitian, Matrix.mul_one]
    simp_rw [hblock]
    exact sum_blockEmbed_mul_conjTranspose d
  have hsum_fVec : ∑ q : BlockDiagIdx d, vecProj (fVec q) = 1 := by
    rw [Fintype.sum_sigma]
    have hblock : ∀ ℓ : Fin K, ∑ j : Fin (d ℓ), vecProj (fVec ⟨ℓ, j⟩) =
        blockEmbed d ℓ * (blockEmbed d ℓ)ᴴ := by
      intro ℓ
      dsimp only [fVec]
      simp_rw [hvVec_app, hvecProj_embed, ← Matrix.sum_mul, ← Matrix.mul_sum,
        sum_vecProj_eigenvectorBasis (hσ ℓ).isHermitian, Matrix.mul_one]
    simp_rw [hblock]
    exact sum_blockEmbed_mul_conjTranspose d
  have he_norm1 : ∀ p : BlockDiagIdx d, (star (eVec p) ⬝ᵥ eVec p).re = 1 := by
    intro ⟨ℓ, i⟩
    have h1 : star (eVec ⟨ℓ, i⟩) ⬝ᵥ eVec ⟨ℓ, i⟩ = star (uVec ℓ i) ⬝ᵥ uVec ℓ i := by
      dsimp only [eVec]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        blockEmbed_conjTranspose_mul_self, Matrix.one_mulVec]
    have h2 : star (uVec ℓ i) ⬝ᵥ uVec ℓ i = 1 := by
      have h := orthonormal_iff_ite.mp (hρ ℓ).isHermitian.eigenvectorBasis.orthonormal i i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [huVec_app] using h
    rw [h1, h2, Complex.one_re]
  have hf_norm1 : ∀ q : BlockDiagIdx d, (star (fVec q) ⬝ᵥ fVec q).re = 1 := by
    intro ⟨ℓ, j⟩
    have h1 : star (fVec ⟨ℓ, j⟩) ⬝ᵥ fVec ⟨ℓ, j⟩ = star (vVec ℓ j) ⬝ᵥ vVec ℓ j := by
      dsimp only [fVec]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        blockEmbed_conjTranspose_mul_self, Matrix.one_mulVec]
    have h2 : star (vVec ℓ j) ⬝ᵥ vVec ℓ j = 1 := by
      have h := orthonormal_iff_ite.mp (hσ ℓ).isHermitian.eigenvectorBasis.orthonormal j j
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [hvVec_app] using h
    rw [h1, h2, Complex.one_re]
  have hef_cross : ∀ (p q : BlockDiagIdx d),
      star (eVec p) ⬝ᵥ fVec q =
        if h : p.1 = q.1 then
          star (uVec p.1 p.2) ⬝ᵥ vVec p.1 (h ▸ q.2)
        else 0 := by
    intro ⟨ℓ, i⟩ ⟨ℓ', j⟩
    dsimp only [eVec, fVec]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    by_cases h : ℓ = ℓ'
    · subst h
      rw [dif_pos rfl, blockEmbed_conjTranspose_mul_self, Matrix.one_mulVec]
    · rw [dif_neg h, blockEmbed_conjTranspose_mul_of_ne d h, Matrix.zero_mulVec, dotProduct_zero]
  have hρ_quad : ∀ p : BlockDiagIdx d,
      (star (eVec p) ⬝ᵥ (Φ.encTotal.apply A₀ *ᵥ eVec p)).re =
        (hρ p.1).isHermitian.eigenvalues p.2 := by
    intro ⟨ℓ, i⟩
    have hmat : (blockEmbed d ℓ)ᴴ * Φ.encTotal.apply A₀ * blockEmbed d ℓ = (Φ.enc ℓ).apply A₀ := by
      rw [Φ.encTotal_apply A₀, Matrix.mul_sum, Matrix.sum_mul]
      rw [Finset.sum_eq_single ℓ]
      · calc (blockEmbed d ℓ)ᴴ * (blockEmbed d ℓ * (Φ.enc ℓ).apply A₀ * (blockEmbed d ℓ)ᴴ) *
              blockEmbed d ℓ
            = ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ) * (Φ.enc ℓ).apply A₀ *
                ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ) := by simp only [Matrix.mul_assoc]
          _ = (Φ.enc ℓ).apply A₀ := by
              rw [blockEmbed_conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
      · intro ℓ' _ hne
        have h0 := blockEmbed_conjTranspose_mul_of_ne d (Ne.symm hne)
        calc (blockEmbed d ℓ)ᴴ * (blockEmbed d ℓ' * (Φ.enc ℓ').apply A₀ * (blockEmbed d ℓ')ᴴ) *
              blockEmbed d ℓ
            = ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ') * (Φ.enc ℓ').apply A₀ *
                ((blockEmbed d ℓ')ᴴ * blockEmbed d ℓ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have h1 : star (eVec ⟨ℓ, i⟩) ⬝ᵥ (Φ.encTotal.apply A₀ *ᵥ eVec ⟨ℓ, i⟩) =
        star (uVec ℓ i) ⬝ᵥ ((Φ.enc ℓ).apply A₀ *ᵥ uVec ℓ i) := by
      dsimp only [eVec]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hmat]
    have heig : (Φ.enc ℓ).apply A₀ *ᵥ uVec ℓ i =
        (((hρ ℓ).isHermitian.eigenvalues i : ℝ) : ℂ) • uVec ℓ i := by
      rw [huVec_app]; exact (hρ ℓ).isHermitian.mulVec_eigenvectorBasis i
    have h2 : star (uVec ℓ i) ⬝ᵥ uVec ℓ i = 1 := by
      have h := orthonormal_iff_ite.mp (hρ ℓ).isHermitian.eigenvectorBasis.orthonormal i i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [huVec_app] using h
    rw [h1, heig, dotProduct_smul, h2, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hσ_quad : ∀ q : BlockDiagIdx d,
      (star (fVec q) ⬝ᵥ (Φ.encTotal.apply B₀ *ᵥ fVec q)).re =
        (hσ q.1).isHermitian.eigenvalues q.2 := by
    intro ⟨ℓ, j⟩
    have hmat : (blockEmbed d ℓ)ᴴ * Φ.encTotal.apply B₀ * blockEmbed d ℓ = (Φ.enc ℓ).apply B₀ := by
      rw [Φ.encTotal_apply B₀, Matrix.mul_sum, Matrix.sum_mul]
      rw [Finset.sum_eq_single ℓ]
      · calc (blockEmbed d ℓ)ᴴ * (blockEmbed d ℓ * (Φ.enc ℓ).apply B₀ * (blockEmbed d ℓ)ᴴ) *
              blockEmbed d ℓ
            = ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ) * (Φ.enc ℓ).apply B₀ *
                ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ) := by simp only [Matrix.mul_assoc]
          _ = (Φ.enc ℓ).apply B₀ := by
              rw [blockEmbed_conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
      · intro ℓ' _ hne
        have h0 := blockEmbed_conjTranspose_mul_of_ne d (Ne.symm hne)
        calc (blockEmbed d ℓ)ᴴ * (blockEmbed d ℓ' * (Φ.enc ℓ').apply B₀ * (blockEmbed d ℓ')ᴴ) *
              blockEmbed d ℓ
            = ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ') * (Φ.enc ℓ').apply B₀ *
                ((blockEmbed d ℓ')ᴴ * blockEmbed d ℓ) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have h1 : star (fVec ⟨ℓ, j⟩) ⬝ᵥ (Φ.encTotal.apply B₀ *ᵥ fVec ⟨ℓ, j⟩) =
        star (vVec ℓ j) ⬝ᵥ ((Φ.enc ℓ).apply B₀ *ᵥ vVec ℓ j) := by
      dsimp only [fVec]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hmat]
    have heig : (Φ.enc ℓ).apply B₀ *ᵥ vVec ℓ j =
        (((hσ ℓ).isHermitian.eigenvalues j : ℝ) : ℂ) • vVec ℓ j := by
      rw [hvVec_app]; exact (hσ ℓ).isHermitian.mulVec_eigenvectorBasis j
    have h2 : star (vVec ℓ j) ⬝ᵥ vVec ℓ j = 1 := by
      have h := orthonormal_iff_ite.mp (hσ ℓ).isHermitian.eigenvectorBasis.orthonormal j j
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [hvVec_app] using h
    rw [h1, heig, dotProduct_smul, h2, smul_eq_mul, mul_one, Complex.ofReal_re]
  let Pt := Φ.encTotal.apply P
  let Qt := Φ.encTotal.apply Q
  have hPt_psd : Pt.PosSemidef := Φ.encTotal.apply_posSemidef hP
  have hQt_psd : Qt.PosSemidef := Φ.encTotal.apply_posSemidef hQ
  have hPt_le1 : LoewnerLE Pt 1 := by
    apply psd_le_one_of_trace_re_le_one hPt_psd
    dsimp only [Pt]; rw [Φ.encTotal.apply_trace]; exact hPtr
  have hQt_le1 : LoewnerLE Qt 1 := by
    apply psd_le_one_of_trace_re_le_one hQt_psd
    dsimp only [Qt]; rw [Φ.encTotal.apply_trace]; exact hQtr
  have hPt_dom : LoewnerLE Pt ((Real.exp (n * x) : ℂ) • Φ.encTotal.apply A₀) := by
    have := Φ.encTotal.apply_loewnerLE hPA
    rwa [Φ.encTotal.apply_smul] at this
  have hQt_dom : LoewnerLE Qt ((Real.exp (n * y) : ℂ) • Φ.encTotal.apply B₀) := by
    have := Φ.encTotal.apply_loewnerLE hQB
    rwa [Φ.encTotal.apply_smul] at this
  obtain ⟨ΨP, ΨQ, hΨP, hΨQ, htr⟩ := uhlmann_exists_optimal_purification hPt_psd hQt_psd
  let ξ : BlockDiagIdx d → (BlockDiagIdx d → ℂ) := fun p => ΨPᴴ *ᵥ eVec p
  let η : BlockDiagIdx d → (BlockDiagIdx d → ℂ) := fun q => ΨQᴴ *ᵥ fVec q
  have hξ_norm : ∀ p : BlockDiagIdx d,
      (star (ξ p) ⬝ᵥ ξ p).re = (star (eVec p) ⬝ᵥ (Pt *ᵥ eVec p)).re := by
    intro p
    have : star (ξ p) ⬝ᵥ ξ p = star (eVec p) ⬝ᵥ (Pt *ᵥ eVec p) := by
      dsimp only [ξ]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hΨP]
    rw [this]
  have hη_norm : ∀ q : BlockDiagIdx d,
      (star (η q) ⬝ᵥ η q).re = (star (fVec q) ⬝ᵥ (Qt *ᵥ fVec q)).re := by
    intro q
    have : star (η q) ⬝ᵥ η q = star (fVec q) ⬝ᵥ (Qt *ᵥ fVec q) := by
      dsimp only [η]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hΨQ]
    rw [this]
  have htr_decomp : (ΨPᴴ * ΨQ).trace =
      ∑ p : BlockDiagIdx d, ∑ q : BlockDiagIdx d,
        (star (eVec p) ⬝ᵥ fVec q) * (star (η q) ⬝ᵥ ξ p) := by
    have hins : ΨPᴴ * ΨQ =
        ∑ p : BlockDiagIdx d, ∑ q : BlockDiagIdx d,
          ΨPᴴ * (vecProj (eVec p) * vecProj (fVec q)) * ΨQ := by
      calc ΨPᴴ * ΨQ
          = ΨPᴴ * ((∑ p, vecProj (eVec p)) * (∑ q, vecProj (fVec q))) * ΨQ := by
              rw [hsum_eVec, hsum_fVec, Matrix.mul_one, Matrix.mul_one]
        _ = ∑ p, ∑ q, ΨPᴴ * (vecProj (eVec p) * vecProj (fVec q)) * ΨQ := by
              rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]
    rw [hins, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun q _ => trace_mul_vecProj_mul_vecProj ΨP ΨQ (eVec p) (fVec q)
  have hcollapse : (∑ p : BlockDiagIdx d, ∑ q : BlockDiagIdx d,
        (star (eVec p) ⬝ᵥ fVec q) * (star (η q) ⬝ᵥ ξ p)) =
      ∑ e ∈ E, (star (uVec e.1 e.2.1) ⬝ᵥ vVec e.1 e.2.2) *
        (star (η ⟨e.1, e.2.2⟩) ⬝ᵥ ξ ⟨e.1, e.2.1⟩) := by
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    have hsame_ℓ : ∀ (ℓ : Fin K) (i : Fin (d ℓ)),
        (∑ ℓ' : Fin K, ∑ j : Fin (d ℓ'),
          (star (eVec ⟨ℓ, i⟩) ⬝ᵥ fVec ⟨ℓ', j⟩) * (star (η ⟨ℓ', j⟩) ⬝ᵥ ξ ⟨ℓ, i⟩)) =
        ∑ j : Fin (d ℓ),
          (star (uVec ℓ i) ⬝ᵥ vVec ℓ j) * (star (η ⟨ℓ, j⟩) ⬝ᵥ ξ ⟨ℓ, i⟩) := by
      intro ℓ i
      rw [Finset.sum_eq_single ℓ]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hef_cross ⟨ℓ, i⟩ ⟨ℓ, j⟩, dif_pos rfl]
      · intro ℓ' _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hef_cross ⟨ℓ, i⟩ ⟨ℓ', j⟩, dif_neg (Ne.symm hne), zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hsame_ℓ]
    dsimp only [E]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset
      (Finset.product_subset_product (Finset.subset_univ (I ℓ)) (Finset.subset_univ (J ℓ)))
      fun ij _ hnot => ?_
    by_cases hi : ij.1 ∈ I ℓ
    · have hj : ij.2 ∉ J ℓ := fun hj => hnot (Finset.mem_product.mpr ⟨hi, hj⟩)
      have hmu0 : (hσ ℓ).isHermitian.eigenvalues ij.2 = 0 := by
        have hle0 : (hσ ℓ).isHermitian.eigenvalues ij.2 ≤ 0 := by
          by_contra hgt
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩)
        exact le_antisymm hle0 ((hσ ℓ).eigenvalues_nonneg ij.2)
      have hη0_re : (star (η ⟨ℓ, ij.2⟩) ⬝ᵥ η ⟨ℓ, ij.2⟩).re = 0 := by
        have hq_dom := hQt_dom.re_dotProduct_nonneg (fVec ⟨ℓ, ij.2⟩)
        change 0 ≤ (star (fVec ⟨ℓ, ij.2⟩) ⬝ᵥ
          (((Real.exp (n * y) : ℂ) • Φ.encTotal.apply B₀ - Qt) *ᵥ fVec ⟨ℓ, ij.2⟩)).re at hq_dom
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hσ_quad ⟨ℓ, ij.2⟩, hmu0, mul_zero] at hq_dom
        have hnn := hQt_psd.re_dotProduct_nonneg (fVec ⟨ℓ, ij.2⟩)
        rw [hη_norm]
        exact le_antisymm (by linarith) hnn
      have hcs := psd_cauchy_schwarz (Matrix.PosSemidef.one (n := BlockDiagIdx d) (R := ℂ))
        (ξ ⟨ℓ, ij.1⟩) (η ⟨ℓ, ij.2⟩)
      simp only [Matrix.one_mulVec, hη0_re, mul_zero] at hcs
      have h0 : star (η ⟨ℓ, ij.2⟩) ⬝ᵥ ξ ⟨ℓ, ij.1⟩ = 0 :=
        norm_eq_zero.mp (by nlinarith [norm_nonneg (star (η ⟨ℓ, ij.2⟩) ⬝ᵥ ξ ⟨ℓ, ij.1⟩)])
      rw [h0, mul_zero]
    · have hlam0 : (hρ ℓ).isHermitian.eigenvalues ij.1 = 0 := by
        have hle0 : (hρ ℓ).isHermitian.eigenvalues ij.1 ≤ 0 := by
          by_contra hgt
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩)
        exact le_antisymm hle0 ((hρ ℓ).eigenvalues_nonneg ij.1)
      have hξ0_re : (star (ξ ⟨ℓ, ij.1⟩) ⬝ᵥ ξ ⟨ℓ, ij.1⟩).re = 0 := by
        have hp_dom := hPt_dom.re_dotProduct_nonneg (eVec ⟨ℓ, ij.1⟩)
        change 0 ≤ (star (eVec ⟨ℓ, ij.1⟩) ⬝ᵥ
          (((Real.exp (n * x) : ℂ) • Φ.encTotal.apply A₀ - Pt) *ᵥ eVec ⟨ℓ, ij.1⟩)).re at hp_dom
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hρ_quad ⟨ℓ, ij.1⟩, hlam0, mul_zero] at hp_dom
        have hnn := hPt_psd.re_dotProduct_nonneg (eVec ⟨ℓ, ij.1⟩)
        rw [hξ_norm]
        exact le_antisymm (by linarith) hnn
      have hcs := psd_cauchy_schwarz (Matrix.PosSemidef.one (n := BlockDiagIdx d) (R := ℂ))
        (ξ ⟨ℓ, ij.1⟩) (η ⟨ℓ, ij.2⟩)
      simp only [Matrix.one_mulVec, hξ0_re, zero_mul] at hcs
      have h0 : star (η ⟨ℓ, ij.2⟩) ⬝ᵥ ξ ⟨ℓ, ij.1⟩ = 0 :=
        norm_eq_zero.mp (by nlinarith [norm_nonneg (star (η ⟨ℓ, ij.2⟩) ⬝ᵥ ξ ⟨ℓ, ij.1⟩)])
      rw [h0, mul_zero]
  have hF_le_Pt : rootFidelity P Q ≤ rootFidelity Pt Qt :=
    rootFidelity_cptp_mono Φ.encTotal hP hQ
  have hF_Pt_eq : rootFidelity Pt Qt = ‖(ΨPᴴ * ΨQ).trace‖ := by
    rw [htr, Complex.norm_real, Real.norm_of_nonneg (rootFidelity_nonneg Pt Qt)]
  rw [hF_Pt_eq, htr_decomp, hcollapse] at hF_le_Pt
  refine le_trans hF_le_Pt (le_trans (norm_sum_le E _) (Finset.sum_le_sum fun e he => ?_))
  rcases e with ⟨ℓ, i, j⟩
  have hij : (i, j) ∈ I ℓ ×ˢ J ℓ := (Finset.mem_sigma.mp he).2
  have hi : i ∈ I ℓ := (Finset.mem_product.mp hij).1
  have hj : j ∈ J ℓ := (Finset.mem_product.mp hij).2
  have hlam_pos : 0 < (hρ ℓ).isHermitian.eigenvalues i := (Finset.mem_filter.mp hi).2
  have hmu_pos : 0 < (hσ ℓ).isHermitian.eigenvalues j := (Finset.mem_filter.mp hj).2
  have hlam_exp : (hρ ℓ).isHermitian.eigenvalues i = Real.exp (-(n : ℝ) * a ℓ i) := by
    rw [ha_def ℓ i hi]
    have : -(n : ℝ) * (-Real.log ((hρ ℓ).isHermitian.eigenvalues i) / (n : ℝ)) =
        Real.log ((hρ ℓ).isHermitian.eigenvalues i) := by field_simp [hn_pos.ne']
    rw [this, Real.exp_log hlam_pos]
  have hmu_exp : (hσ ℓ).isHermitian.eigenvalues j = Real.exp (-(n : ℝ) * b ℓ j) := by
    rw [hb_def ℓ j hj]
    have : -(n : ℝ) * (-Real.log ((hσ ℓ).isHermitian.eigenvalues j) / (n : ℝ)) =
        Real.log ((hσ ℓ).isHermitian.eigenvalues j) := by field_simp [hn_pos.ne']
    rw [this, Real.exp_log hmu_pos]
  have hξ_bound : (star (ξ ⟨ℓ, i⟩) ⬝ᵥ ξ ⟨ℓ, i⟩).re ≤
      Real.exp (-(n : ℝ) * posPart (a ℓ i - x)) := by
    rw [hξ_norm]
    have hb1 : (star (eVec ⟨ℓ, i⟩) ⬝ᵥ (Pt *ᵥ eVec ⟨ℓ, i⟩)).re ≤ 1 := by
      have hq := hPt_le1.re_dotProduct_nonneg (eVec ⟨ℓ, i⟩)
      change 0 ≤ (star (eVec ⟨ℓ, i⟩) ⬝ᵥ ((1 - Pt) *ᵥ eVec ⟨ℓ, i⟩)).re at hq
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
        he_norm1] at hq
      linarith
    have hb2 : (star (eVec ⟨ℓ, i⟩) ⬝ᵥ (Pt *ᵥ eVec ⟨ℓ, i⟩)).re ≤
        Real.exp (-(n : ℝ) * (a ℓ i - x)) := by
      have hq := hPt_dom.re_dotProduct_nonneg (eVec ⟨ℓ, i⟩)
      change 0 ≤ (star (eVec ⟨ℓ, i⟩) ⬝ᵥ
        (((Real.exp (n * x) : ℂ) • Φ.encTotal.apply A₀ - Pt) *ᵥ eVec ⟨ℓ, i⟩)).re at hq
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hρ_quad ⟨ℓ, i⟩, hlam_exp, ← Real.exp_add] at hq
      have hexp_eq : (n : ℝ) * x + -(n : ℝ) * a ℓ i = -(n : ℝ) * (a ℓ i - x) := by ring
      rw [hexp_eq] at hq
      linarith
    by_cases hax : 0 ≤ a ℓ i - x
    · rw [posPart_eq_self_of_nonneg hax]; exact hb2
    · rw [posPart_eq_zero_of_nonpos (le_of_not_ge hax), mul_zero, Real.exp_zero]; exact hb1
  have hη_bound : (star (η ⟨ℓ, j⟩) ⬝ᵥ η ⟨ℓ, j⟩).re ≤
      Real.exp (-(n : ℝ) * posPart (b ℓ j - y)) := by
    rw [hη_norm]
    have hb1 : (star (fVec ⟨ℓ, j⟩) ⬝ᵥ (Qt *ᵥ fVec ⟨ℓ, j⟩)).re ≤ 1 := by
      have hq := hQt_le1.re_dotProduct_nonneg (fVec ⟨ℓ, j⟩)
      change 0 ≤ (star (fVec ⟨ℓ, j⟩) ⬝ᵥ ((1 - Qt) *ᵥ fVec ⟨ℓ, j⟩)).re at hq
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
        hf_norm1] at hq
      linarith
    have hb2 : (star (fVec ⟨ℓ, j⟩) ⬝ᵥ (Qt *ᵥ fVec ⟨ℓ, j⟩)).re ≤
        Real.exp (-(n : ℝ) * (b ℓ j - y)) := by
      have hq := hQt_dom.re_dotProduct_nonneg (fVec ⟨ℓ, j⟩)
      change 0 ≤ (star (fVec ⟨ℓ, j⟩) ⬝ᵥ
        (((Real.exp (n * y) : ℂ) • Φ.encTotal.apply B₀ - Qt) *ᵥ fVec ⟨ℓ, j⟩)).re at hq
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hσ_quad ⟨ℓ, j⟩, hmu_exp, ← Real.exp_add] at hq
      have hexp_eq : (n : ℝ) * y + -(n : ℝ) * b ℓ j = -(n : ℝ) * (b ℓ j - y) := by ring
      rw [hexp_eq] at hq
      linarith
    by_cases hby : 0 ≤ b ℓ j - y
    · rw [posPart_eq_self_of_nonneg hby]; exact hb2
    · rw [posPart_eq_zero_of_nonpos (le_of_not_ge hby), mul_zero, Real.exp_zero]; exact hb1
  have hcs := psd_cauchy_schwarz (Matrix.PosSemidef.one (n := BlockDiagIdx d) (R := ℂ))
    (ξ ⟨ℓ, i⟩) (η ⟨ℓ, j⟩)
  simp only [Matrix.one_mulVec] at hcs
  have hξ_nn : 0 ≤ (star (ξ ⟨ℓ, i⟩) ⬝ᵥ ξ ⟨ℓ, i⟩).re := by
    rw [hξ_norm]; exact hPt_psd.re_dotProduct_nonneg _
  have hη_nn : 0 ≤ (star (η ⟨ℓ, j⟩) ⬝ᵥ η ⟨ℓ, j⟩).re := by
    rw [hη_norm]; exact hQt_psd.re_dotProduct_nonneg _
  have hprod_sq : ‖(star (uVec ℓ i) ⬝ᵥ vVec ℓ j) * (star (η ⟨ℓ, j⟩) ⬝ᵥ ξ ⟨ℓ, i⟩)‖ ^ 2 ≤
      (Real.exp (-(n : ℝ) * edgePenaltyKernel uY (a ℓ i) (b ℓ j) rn x y / 2)) ^ 2 := by
    rw [norm_mul, mul_pow]
    have h1 : ‖star (uVec ℓ i) ⬝ᵥ vVec ℓ j‖ ^ 2 ≤
        Real.exp (-(n : ℝ) * (rn * uY (a ℓ i / rn) (b ℓ j / rn))) := by
      rw [huVec_app, hvVec_app]
      exact hedge_overlap ℓ i j hi hj
    have h2 : ‖star (η ⟨ℓ, j⟩) ⬝ᵥ ξ ⟨ℓ, i⟩‖ ^ 2 ≤
        Real.exp (-(n : ℝ) * posPart (a ℓ i - x)) *
          Real.exp (-(n : ℝ) * posPart (b ℓ j - y)) :=
      le_trans hcs (mul_le_mul hξ_bound hη_bound hη_nn
        (le_of_lt (Real.exp_pos (-(n : ℝ) * posPart (a ℓ i - x)))))
    calc ‖star (uVec ℓ i) ⬝ᵥ vVec ℓ j‖ ^ 2 * ‖star (η ⟨ℓ, j⟩) ⬝ᵥ ξ ⟨ℓ, i⟩‖ ^ 2
        ≤ Real.exp (-(n : ℝ) * (rn * uY (a ℓ i / rn) (b ℓ j / rn))) *
            (Real.exp (-(n : ℝ) * posPart (a ℓ i - x)) *
              Real.exp (-(n : ℝ) * posPart (b ℓ j - y))) :=
          mul_le_mul h1 h2 (sq_nonneg _)
            (le_of_lt (Real.exp_pos (-(n : ℝ) * (rn * uY (a ℓ i / rn) (b ℓ j / rn)))))
      _ = (Real.exp (-(n : ℝ) * edgePenaltyKernel uY (a ℓ i) (b ℓ j) rn x y / 2)) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
          congr 1
          unfold edgePenaltyKernel
          ring
  nlinarith [norm_nonneg ((star (uVec ℓ i) ⬝ᵥ vVec ℓ j) * (star (η ⟨ℓ, j⟩) ⬝ᵥ ξ ⟨ℓ, i⟩)),
    Real.exp_pos (-(n : ℝ) * edgePenaltyKernel uY (a ℓ i) (b ℓ j) rn x y / 2)]

/-- **Necessity Spectral Transfer Theorem**:
Suppose `X` and `Y` are non-orthogonal binary quantum experiments with `Y.DisjointSupport`,
and `Φ : BlockDiagChannel (Fin n → idxX) (Fin m → idxY) K d` (`n ≥ 1, m ≥ 1`) achieves exact
conversion `Φ(A^{\otimes n}) = C^{\otimes m}` and `Φ(B^{\otimes n}) = D^{\otimes m}`.
Then `1 ≤ totalBlockDim d`, and there exist same-block positive-spectrum sets
`I ℓ, J ℓ : Finset (Fin (d ℓ))` and non-negative costs `a ℓ : Fin (d ℓ) → ℝ`,
`b ℓ : Fin (d ℓ) → ℝ` such that:
1. `(I ℓ).card + (J ℓ).card ≤ d ℓ` on every block `ℓ : Fin K`;
2. The active edge set `E = Finset.univ.sigma (fun ℓ => I ℓ ×ˢ J ℓ)` is nonempty (`hE`)
   with `E.card ≤ ∑ ℓ, (d ℓ)^2 / 4`;
3. `0 ≤ a ℓ i` and `0 ≤ b ℓ j` for all `ℓ, i, j`;
4. Uniformly for all rate exponents `x ≥ 0` and `y ≥ 0` (at rate `r_n = (m : ℝ) / (n : ℝ)`):
   `finiteJointExponent X n x y ≥ E.inf' hE (fun e => edgePenaltyKernel (experimentEnvelope Y) (a e.1 e.2.1) (b e.1 e.2.2) ((m : ℝ) / (n : ℝ)) x y) - 4 * Real.log (totalBlockDim d) / (n : ℝ)`. -/
theorem necessity_spectral_transfer {idxX idxY : Type*}
    [Fintype idxX] [DecidableEq idxX] [Fintype idxY] [DecidableEq idxY]
    {X : BinaryExperiment idxX} {Y : BinaryExperiment idxY}
    (hX_non : X.NonOrthogonal) (hY_disj : Y.DisjointSupport) (hY_non : Y.NonOrthogonal)
    {n m K : ℕ} {d : Fin K → ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Φ : BlockDiagChannel (Fin n → idxX) (Fin m → idxY) K d)
    (hΦ0 : Φ.apply (tensorPowerMat X.state0 n) = tensorPowerMat Y.state0 m)
    (hΦ1 : Φ.apply (tensorPowerMat X.state1 n) = tensorPowerMat Y.state1 m) :
    1 ≤ totalBlockDim d ∧
    ∃ (I J : ∀ ℓ : Fin K, Finset (Fin (d ℓ)))
      (hE : (Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).Nonempty)
      (a b : ∀ ℓ : Fin K, Fin (d ℓ) → ℝ),
      (∀ ℓ : Fin K, (I ℓ).card + (J ℓ).card ≤ d ℓ) ∧
      (Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).card ≤ ∑ ℓ : Fin K, (d ℓ) ^ 2 / 4 ∧
      (∀ ℓ i, 0 ≤ a ℓ i) ∧
      (∀ ℓ j, 0 ≤ b ℓ j) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        finiteJointExponent X n x y ≥
          (Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).inf' hE
            (fun e => edgePenaltyKernel (experimentEnvelope Y)
              (a e.1 e.2.1) (b e.1 e.2.2) ((m : ℝ) / (n : ℝ)) x y) -
          4 * Real.log (totalBlockDim d) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hAn : IsQuantumState (tensorPowerMat X.state0 n) := tensorPowerMat_isQuantumState X.h0 n
  have hBn : IsQuantumState (tensorPowerMat X.state1 n) := tensorPowerMat_isQuantumState X.h1 n
  have hCm : IsQuantumState (tensorPowerMat Y.state0 m) := tensorPowerMat_isQuantumState Y.h0 m
  have hDm : IsQuantumState (tensorPowerMat Y.state1 m) := tensorPowerMat_isQuantumState Y.h1 m
  have hOut_disj : LinearMap.range (Φ.apply (tensorPowerMat X.state0 n)).mulVecLin ⊓
      LinearMap.range (Φ.apply (tensorPowerMat X.state1 n)).mulVecLin = ⊥ := by
    rw [hΦ0, hΦ1]
    exact tensorPowerMat_disjoint_range Y.state0 Y.state1 hY_disj hm
  have hρ : ∀ ℓ, ((Φ.enc ℓ).apply (tensorPowerMat X.state0 n)).PosSemidef :=
    fun ℓ => (Φ.enc ℓ).apply_posSemidef hAn.1
  have hσ : ∀ ℓ, ((Φ.enc ℓ).apply (tensorPowerMat X.state1 n)).PosSemidef :=
    fun ℓ => (Φ.enc ℓ).apply_posSemidef hBn.1
  have ⟨hIJ_sum0, _, hIJ_tot0⟩ := same_block_posEigen_bounds Φ hAn.1 hBn.1 hOut_disj
  -- Eigenvalues of `(Φ.enc ℓ).apply A_n` and `(Φ.enc ℓ).apply B_n` are at most `1`:
  have hρ_tr_le1 : ∀ ℓ : Fin K, ((Φ.enc ℓ).apply (tensorPowerMat X.state0 n)).trace.re ≤ 1 := by
    intro ℓ
    have htot : ∑ k : Fin K, ((Φ.enc k).apply (tensorPowerMat X.state0 n)).trace.re = 1 := by
      have hc : ∑ k : Fin K, ((Φ.enc k).apply (tensorPowerMat X.state0 n)).trace = 1 := by
        calc ∑ k : Fin K, ((Φ.enc k).apply (tensorPowerMat X.state0 n)).trace
            = ∑ k : Fin K, ((Φ.dec k).apply ((Φ.enc k).apply (tensorPowerMat X.state0 n))).trace := by
                refine Finset.sum_congr rfl fun k _ => ((Φ.dec k).apply_trace _).symm
          _ = (Φ.apply (tensorPowerMat X.state0 n)).trace := (Matrix.trace_sum _ _).symm
          _ = (tensorPowerMat Y.state0 m).trace := by rw [hΦ0]
          _ = 1 := hCm.2
      have hre := congr_arg Complex.re hc
      rwa [Complex.re_sum, Complex.one_re] at hre
    rw [← htot]
    exact Finset.single_le_sum (fun k _ => posSemidef_trace_re_nonneg (hρ k)) (Finset.mem_univ ℓ)
  have hσ_tr_le1 : ∀ ℓ : Fin K, ((Φ.enc ℓ).apply (tensorPowerMat X.state1 n)).trace.re ≤ 1 := by
    intro ℓ
    have htot : ∑ k : Fin K, ((Φ.enc k).apply (tensorPowerMat X.state1 n)).trace.re = 1 := by
      have hc : ∑ k : Fin K, ((Φ.enc k).apply (tensorPowerMat X.state1 n)).trace = 1 := by
        calc ∑ k : Fin K, ((Φ.enc k).apply (tensorPowerMat X.state1 n)).trace
            = ∑ k : Fin K, ((Φ.dec k).apply ((Φ.enc k).apply (tensorPowerMat X.state1 n))).trace := by
                refine Finset.sum_congr rfl fun k _ => ((Φ.dec k).apply_trace _).symm
          _ = (Φ.apply (tensorPowerMat X.state1 n)).trace := (Matrix.trace_sum _ _).symm
          _ = (tensorPowerMat Y.state1 m).trace := by rw [hΦ1]
          _ = 1 := hDm.2
      have hre := congr_arg Complex.re hc
      rwa [Complex.re_sum, Complex.one_re] at hre
    rw [← htot]
    exact Finset.single_le_sum (fun k _ => posSemidef_trace_re_nonneg (hσ k)) (Finset.mem_univ ℓ)
  obtain ⟨a, ha_eq⟩ : ∃ a : ∀ ℓ : Fin K, Fin (d ℓ) → ℝ,
      a = fun ℓ i =>
        if i ∈ posEigenSet ((Φ.enc ℓ).apply (tensorPowerMat X.state0 n)) (hρ ℓ) then
          -Real.log ((hρ ℓ).isHermitian.eigenvalues i) / (n : ℝ)
        else 0 := ⟨_, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b : ∀ ℓ : Fin K, Fin (d ℓ) → ℝ,
      b = fun ℓ j =>
        if j ∈ posEigenSet ((Φ.enc ℓ).apply (tensorPowerMat X.state1 n)) (hσ ℓ) then
          -Real.log ((hσ ℓ).isHermitian.eigenvalues j) / (n : ℝ)
        else 0 := ⟨_, rfl⟩
  have ha_nn : ∀ ℓ i, 0 ≤ a ℓ i := by
    intro ℓ i; rw [ha_eq]; dsimp only
    split_ifs with hi
    · have hpos : 0 < (hρ ℓ).isHermitian.eigenvalues i := (Finset.mem_filter.mp hi).2
      have hle1 : (hρ ℓ).isHermitian.eigenvalues i ≤ 1 := by
        have htr : ((Φ.enc ℓ).apply (tensorPowerMat X.state0 n)).trace.re =
            ∑ k, (hρ ℓ).isHermitian.eigenvalues k := by
          rw [(hρ ℓ).isHermitian.trace_eq_sum_eigenvalues]; simp
        exact le_trans (Finset.single_le_sum (fun k _ => (hρ ℓ).eigenvalues_nonneg k)
          (Finset.mem_univ i)) (htr ▸ hρ_tr_le1 ℓ)
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (le_of_lt hpos) hle1)) (le_of_lt hn_pos)
    · exact le_refl 0
  have hb_nn : ∀ ℓ j, 0 ≤ b ℓ j := by
    intro ℓ j; rw [hb_eq]; dsimp only
    split_ifs with hj
    · have hpos : 0 < (hσ ℓ).isHermitian.eigenvalues j := (Finset.mem_filter.mp hj).2
      have hle1 : (hσ ℓ).isHermitian.eigenvalues j ≤ 1 := by
        have htr : ((Φ.enc ℓ).apply (tensorPowerMat X.state1 n)).trace.re =
            ∑ k, (hσ ℓ).isHermitian.eigenvalues k := by
          rw [(hσ ℓ).isHermitian.trace_eq_sum_eigenvalues]; simp
        exact le_trans (Finset.single_le_sum (fun k _ => (hσ ℓ).eigenvalues_nonneg k)
          (Finset.mem_univ j)) (htr ▸ hσ_tr_le1 ℓ)
      exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (le_of_lt hpos) hle1)) (le_of_lt hn_pos)
    · exact le_refl 0
  have ha_def : ∀ ℓ (i : Fin (d ℓ)),
      i ∈ posEigenSet ((Φ.enc ℓ).apply (tensorPowerMat X.state0 n)) (hρ ℓ) →
      a ℓ i = -Real.log ((hρ ℓ).isHermitian.eigenvalues i) / (n : ℝ) := by
    intro ℓ i hi; rw [ha_eq]; dsimp only; rw [if_pos hi]
  have hb_def : ∀ ℓ (j : Fin (d ℓ)),
      j ∈ posEigenSet ((Φ.enc ℓ).apply (tensorPowerMat X.state1 n)) (hσ ℓ) →
      b ℓ j = -Real.log ((hσ ℓ).isHermitian.eigenvalues j) / (n : ℝ) := by
    intro ℓ j hj; rw [hb_eq]; dsimp only; rw [if_pos hj]
  have hedge_overlap : ∀ (ℓ : Fin K) (i j : Fin (d ℓ)),
      i ∈ posEigenSet ((Φ.enc ℓ).apply (tensorPowerMat X.state0 n)) (hρ ℓ) →
      j ∈ posEigenSet ((Φ.enc ℓ).apply (tensorPowerMat X.state1 n)) (hσ ℓ) →
      ‖star ((hρ ℓ).isHermitian.eigenvectorBasis i).ofLp ⬝ᵥ
        ((hσ ℓ).isHermitian.eigenvectorBasis j).ofLp‖ ^ 2 ≤
        Real.exp (-(n : ℝ) * (((m : ℝ) / (n : ℝ)) *
          experimentEnvelope Y (a ℓ i / ((m : ℝ) / (n : ℝ)))
            (b ℓ j / ((m : ℝ) / (n : ℝ))))) := by
    intro ℓ i j hi hj
    have hlam_pos : 0 < (hρ ℓ).isHermitian.eigenvalues i := (Finset.mem_filter.mp hi).2
    have hmu_pos : 0 < (hσ ℓ).isHermitian.eigenvalues j := (Finset.mem_filter.mp hj).2
    have hD0 : LoewnerLE ((Φ.dec ℓ).apply ((Φ.enc ℓ).apply (tensorPowerMat X.state0 n)))
        (tensorPowerMat Y.state0 m) := by
      have h := Φ.block_le_apply_of_posSemidef hAn.1 ℓ
      rwa [hΦ0] at h
    have hD1 : LoewnerLE ((Φ.dec ℓ).apply ((Φ.enc ℓ).apply (tensorPowerMat X.state1 n)))
        (tensorPowerMat Y.state1 m) := by
      have h := Φ.block_le_apply_of_posSemidef hBn.1 ℓ
      rwa [hΦ1] at h
    rw [ha_def ℓ i hi, hb_def ℓ j hj]
    exact blockDiag_edge_overlap_sq_le hY_non hn hm (Φ.dec ℓ) (hρ ℓ) (hσ ℓ)
      hD0 hD1 i j hlam_pos hmu_pos
  have hPQ_raw := blockDiag_rootFidelity_le_edge_sum Φ hρ hσ hn_pos
    (experimentEnvelope Y) ((m : ℝ) / (n : ℝ)) a b ha_def hb_def hedge_overlap
  obtain ⟨I, hI_eq⟩ : ∃ I : ∀ ℓ : Fin K, Finset (Fin (d ℓ)),
      I = fun ℓ => posEigenSet ((Φ.enc ℓ).apply (tensorPowerMat X.state0 n)) (hρ ℓ) := ⟨_, rfl⟩
  obtain ⟨J, hJ_eq⟩ : ∃ J : ∀ ℓ : Fin K, Finset (Fin (d ℓ)),
      J = fun ℓ => posEigenSet ((Φ.enc ℓ).apply (tensorPowerMat X.state1 n)) (hσ ℓ) := ⟨_, rfl⟩
  have hIJ_sum : ∀ ℓ : Fin K, (I ℓ).card + (J ℓ).card ≤ d ℓ := by
    rw [hI_eq, hJ_eq]; exact hIJ_sum0
  have hE_card : (Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).card ≤
      ∑ ℓ : Fin K, (d ℓ) ^ 2 / 4 := by
    rw [Finset.card_sigma]
    simp_rw [Finset.card_product]
    rw [hI_eq, hJ_eq]
    exact hIJ_tot0
  have hPQ_sum_bound : ∀ (x y : ℝ) (P Q : Matrix (Fin n → idxX) (Fin n → idxX) ℂ),
      P.PosSemidef → LoewnerLE P ((Real.exp (n * x) : ℂ) • tensorPowerMat X.state0 n) →
      P.trace.re ≤ 1 →
      Q.PosSemidef → LoewnerLE Q ((Real.exp (n * y) : ℂ) • tensorPowerMat X.state1 n) →
      Q.trace.re ≤ 1 →
      rootFidelity P Q ≤
        ∑ e ∈ Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ),
          Real.exp (-(n : ℝ) *
            edgePenaltyKernel (experimentEnvelope Y)
              (a e.1 e.2.1) (b e.1 e.2.2) ((m : ℝ) / (n : ℝ)) x y / 2) := by
    rw [hI_eq, hJ_eq]; exact hPQ_raw
  have hAnBn_F_pos : 0 < rootFidelity (tensorPowerMat X.state0 n) (tensorPowerMat X.state1 n) := by
    have ⟨hre, him⟩ := nonOrthogonal_trace_re_pos hX_non
    have htr_pos : 0 < (tensorPowerMat X.state0 n * tensorPowerMat X.state1 n).trace.re := by
      rw [tensorPowerMat_mul, tensorPowerMat_trace]
      have hCeq : (X.state0 * X.state1).trace = (((X.state0 * X.state1).trace.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [hCeq, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact pow_pos hre n
    have hsq := lt_of_lt_of_le htr_pos (rootFidelity_sq_ge_trace_mul hAn.1 hBn.1)
    by_contra hle0
    have h0 : rootFidelity (tensorPowerMat X.state0 n) (tensorPowerMat X.state1 n) = 0 :=
      le_antisymm (not_lt.mp hle0) (rootFidelity_nonneg _ _)
    rw [h0] at hsq; norm_num at hsq
  have hE : (Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hAn0 : LoewnerLE (tensorPowerMat X.state0 n)
        ((Real.exp (n * 0) : ℂ) • tensorPowerMat X.state0 n) := by
      rw [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
      exact loewnerLE_refl _
    have hBn0 : LoewnerLE (tensorPowerMat X.state1 n)
        ((Real.exp (n * 0) : ℂ) • tensorPowerMat X.state1 n) := by
      rw [mul_zero, Real.exp_zero, Complex.ofReal_one, one_smul]
      exact loewnerLE_refl _
    have hb := hPQ_sum_bound 0 0 (tensorPowerMat X.state0 n) (tensorPowerMat X.state1 n)
      hAn.1 hAn0 (by rw [hAn.2, Complex.one_re])
      hBn.1 hBn0 (by rw [hBn.2, Complex.one_re])
    rw [hem, Finset.sum_empty] at hb
    linarith
  have hL_ge1 : 1 ≤ totalBlockDim d := by
    obtain ⟨⟨ℓ₀, i₀, _⟩, _⟩ := hE
    have hd_pos : 1 ≤ d ℓ₀ := by have := i₀.2; omega
    exact le_trans hd_pos (Finset.single_le_sum (fun k _ => Nat.zero_le (d k)) (Finset.mem_univ ℓ₀))
  have hE_le_Lsq : (Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).card ≤
      (totalBlockDim d) ^ 2 := by
    have h1 : ∑ ℓ : Fin K, (d ℓ) ^ 2 / 4 ≤ ∑ ℓ : Fin K, (d ℓ) ^ 2 :=
      Finset.sum_le_sum fun ℓ _ => Nat.div_le_self _ 4
    have h2 : ∑ ℓ : Fin K, (d ℓ) ^ 2 ≤ (∑ ℓ : Fin K, d ℓ) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun ℓ _ => Nat.zero_le (d ℓ)
    exact le_trans hE_card (le_trans h1 h2)
  refine ⟨hL_ge1, I, J, hE, a, b, hIJ_sum, hE_card, ha_nn, hb_nn, ?_⟩
  intro x y _hx _hy
  obtain ⟨M_inf, hM_inf_eq⟩ : ∃ M_inf : ℝ,
      M_inf = (Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).inf' hE
        (fun e => edgePenaltyKernel (experimentEnvelope Y)
          (a e.1 e.2.1) (b e.1 e.2.2) ((m : ℝ) / (n : ℝ)) x y) := ⟨_, rfl⟩
  rw [← hM_inf_eq]
  have hFSq_pos : 0 < jointExponentFidelitySq (tensorPowerMat X.state0 n) (tensorPowerMat X.state1 n)
      (Real.exp (n * x)) (Real.exp (n * y)) :=
    (jointExponentFidelitySq_pos_and_le_exp hX_non hn x y).1
  have hFSq_ub : jointExponentFidelitySq (tensorPowerMat X.state0 n) (tensorPowerMat X.state1 n)
      (Real.exp (n * x)) (Real.exp (n * y)) ≤
      ((totalBlockDim d : ℝ) ^ 4) * Real.exp (-(n : ℝ) * M_inf) := by
    have hne_set : { v : ℝ | ∃ P Q : Matrix (Fin n → idxX) (Fin n → idxX) ℂ,
        P.PosSemidef ∧ LoewnerLE P ((Real.exp (n * x) : ℂ) • tensorPowerMat X.state0 n) ∧
        P.trace.re ≤ 1 ∧
        Q.PosSemidef ∧ LoewnerLE Q ((Real.exp (n * y) : ℂ) • tensorPowerMat X.state1 n) ∧
        Q.trace.re ≤ 1 ∧
        v = (rootFidelity P Q) ^ 2 }.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      unfold jointExponentFidelitySq at hFSq_pos
      rw [hem, Real.sSup_empty] at hFSq_pos
      linarith
    rw [jointExponentFidelitySq, csSup_le_iff (jointExponentFidelitySq_bddAbove _ _ _ _) hne_set]
    rintro v ⟨P, Q, hP, hPA, hPtr, hQ, hQB, hQtr, rfl⟩
    have hsum_le : rootFidelity P Q ≤ (totalBlockDim d : ℝ) ^ 2 * Real.exp (-(n : ℝ) * M_inf / 2) := by
      calc rootFidelity P Q
          ≤ ∑ e ∈ Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ),
              Real.exp (-(n : ℝ) *
                edgePenaltyKernel (experimentEnvelope Y)
                  (a e.1 e.2.1) (b e.1 e.2.2) ((m : ℝ) / (n : ℝ)) x y / 2) :=
            hPQ_sum_bound x y P Q hP hPA hPtr hQ hQB hQtr
        _ ≤ ∑ _e ∈ Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ),
              Real.exp (-(n : ℝ) * M_inf / 2) := by
            refine Finset.sum_le_sum fun e he => Real.exp_le_exp.mpr ?_
            have hge : M_inf ≤ edgePenaltyKernel (experimentEnvelope Y)
                (a e.1 e.2.1) (b e.1 e.2.2) ((m : ℝ) / (n : ℝ)) x y := by
              rw [hM_inf_eq]
              exact finset_inf'_le_of_mem _ hE _ he
            have := mul_le_mul_of_nonneg_left hge (le_of_lt hn_pos)
            linarith
        _ = ((Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).card : ℝ) *
              Real.exp (-(n : ℝ) * M_inf / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((totalBlockDim d : ℝ) ^ 2) * Real.exp (-(n : ℝ) * M_inf / 2) := by
            have hcard_cast :
                ((Finset.univ.sigma (fun ℓ : Fin K => I ℓ ×ˢ J ℓ)).card : ℝ) ≤
                (totalBlockDim d : ℝ) ^ 2 := by
              exact_mod_cast hE_le_Lsq
            exact mul_le_mul_of_nonneg_right hcard_cast
              (le_of_lt (Real.exp_pos (-(n : ℝ) * M_inf / 2)))
    calc (rootFidelity P Q) ^ 2
        ≤ (((totalBlockDim d : ℝ) ^ 2) * Real.exp (-(n : ℝ) * M_inf / 2)) ^ 2 :=
          pow_le_pow_left₀ (rootFidelity_nonneg P Q) hsum_le 2
      _ = ((totalBlockDim d : ℝ) ^ 4) * Real.exp (-(n : ℝ) * M_inf) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
          have hpow4 : ((totalBlockDim d : ℝ) ^ 2) ^ 2 = (totalBlockDim d : ℝ) ^ 4 := by ring
          have hexp_half : -(n : ℝ) * M_inf / 2 + -(n : ℝ) * M_inf / 2 = -(n : ℝ) * M_inf := by ring
          rw [hpow4, hexp_half]
  have hL_pos : (0 : ℝ) < (totalBlockDim d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hL_ge1)
  have hlog := Real.log_le_log hFSq_pos hFSq_ub
  rw [Real.log_mul (pow_pos hL_pos 4).ne' (Real.exp_pos (-(n : ℝ) * M_inf)).ne',
    Real.log_pow, Real.log_exp] at hlog
  have h4cast : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4cast] at hlog
  unfold finiteJointExponent
  exact neg_inv_mul_ge_sub_div hn_pos hlog

/-! ## 4. Bounded-Box Truncation, `λ`-Scaling Strict Margin, and Single-Qubit Formula -/

/-- First-coordinate truncation identity: for `x ≥ H_{X_0}`, `U_X(x, y) = U_X(H_{X_0}, y)`. -/
lemma experimentEnvelope_trunc_first {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX : X.NonOrthogonal)
    {x : ℝ} (hx : minPosNegLog X.state0 X.h0.1 ≤ x) (y : ℝ) :
    experimentEnvelope X x y = experimentEnvelope X (minPosNegLog X.state0 X.h0.1) y := by
  let HX0 := minPosNegLog X.state0 X.h0.1
  apply le_antisymm
  · rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hX)]
    intro w hw1 hw2
    have hmul : w.1 * HX0 ≤ w.1 * x := mul_le_mul_of_nonneg_left hx hw1.1
    have hmem := le_jointExponentEnvelope_of_mem (experimentSpectralFn_bddAbove hX) hw1 hw2 HX0 y
    change _ ≤ experimentEnvelope X HX0 y at hmem
    linarith
  · rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hX)]
    intro w hw1 hw2
    have hinc := experimentSpectralFn_sub_first_zero_le hX hw1 hw2
    have hmem := le_jointExponentEnvelope_of_mem (experimentSpectralFn_bddAbove hX)
      (w := (0, w.2)) ⟨le_refl 0, zero_le_one⟩ hw2 x y
    change experimentSpectralFn X (0, w.2) - 0 * x - w.2 * y ≤ experimentEnvelope X x y at hmem
    linarith

/-- Second-coordinate truncation identity: for `y ≥ H_{X_1}`, `U_X(x, y) = U_X(x, H_{X_1})`. -/
lemma experimentEnvelope_trunc_second {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX : X.NonOrthogonal)
    (x : ℝ) {y : ℝ} (hy : minPosNegLog X.state1 X.h1.1 ≤ y) :
    experimentEnvelope X x y = experimentEnvelope X x (minPosNegLog X.state1 X.h1.1) := by
  let HX1 := minPosNegLog X.state1 X.h1.1
  apply le_antisymm
  · rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hX)]
    intro w hw1 hw2
    have hmul : w.2 * HX1 ≤ w.2 * y := mul_le_mul_of_nonneg_left hy hw2.1
    have hmem := le_jointExponentEnvelope_of_mem (experimentSpectralFn_bddAbove hX) hw1 hw2 x HX1
    change _ ≤ experimentEnvelope X x HX1 at hmem
    linarith
  · rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hX)]
    intro w hw1 hw2
    have hinc := experimentSpectralFn_sub_second_zero_le hX hw1 hw2
    have hmem := le_jointExponentEnvelope_of_mem (experimentSpectralFn_bddAbove hX)
      (w := (w.1, 0)) hw1 ⟨le_refl 0, zero_le_one⟩ x y
    change experimentSpectralFn X (w.1, 0) - w.1 * x - 0 * y ≤ experimentEnvelope X x y at hmem
    linarith

/-- Exact invariance of `experimentEnvelope X` under clamping `(x, y)` to `(H_{X_0}, H_{X_1})`. -/
theorem experimentEnvelope_min_trunc_eq {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX : X.NonOrthogonal) (x y : ℝ) :
    experimentEnvelope X (min x (minPosNegLog X.state0 X.h0.1))
      (min y (minPosNegLog X.state1 X.h1.1)) =
      experimentEnvelope X x y := by
  let HX0 := minPosNegLog X.state0 X.h0.1
  let HX1 := minPosNegLog X.state1 X.h1.1
  have h1 : experimentEnvelope X (min x HX0) (min y HX1) =
      experimentEnvelope X x (min y HX1) := by
    rcases le_total x HX0 with hx | hx
    · rw [min_eq_left hx]
    · rw [min_eq_right hx, ← experimentEnvelope_trunc_first hX hx (min y HX1)]
  rw [h1]
  rcases le_total y HX1 with hy | hy
  · rw [min_eq_left hy]
  · rw [min_eq_right hy, ← experimentEnvelope_trunc_second hX x hy]

/-- Evaluation of `experimentEnvelope X` at the truncation corner `(H_{X_0}, H_{X_1})`:
`U_X(H_{X_0}, H_{X_1}) = g_X(0, 0)`. -/
theorem experimentEnvelope_at_minPosNegLog {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX : X.NonOrthogonal) :
    experimentEnvelope X (minPosNegLog X.state0 X.h0.1) (minPosNegLog X.state1 X.h1.1) =
      experimentSpectralFn X (0, 0) := by
  apply le_antisymm
  · rw [experimentEnvelope, jointExponentEnvelope_le_iff (experimentSpectralFn_bddAbove hX)]
    intro w hw1 hw2
    have h1 := experimentSpectralFn_sub_first_zero_le hX hw1 hw2
    have h2 := experimentSpectralFn_sub_second_zero_le hX ⟨le_refl 0, zero_le_one⟩ hw2
    linarith
  · exact jointExponentEnvelope_ge_at_zero (experimentSpectralFn_bddAbove hX) _ _

lemma edgePenaltyKernel_le_min_trunc (uY : ℝ → ℝ → ℝ) (a b r x y B₀ B₁ : ℝ) :
    edgePenaltyKernel uY a b r x y ≤
      edgePenaltyKernel uY a b r (min x B₀) (min y B₁) := by
  unfold edgePenaltyKernel posPart
  have hx : max (a - x) 0 ≤ max (a - min x B₀) 0 :=
    max_le_max (sub_le_sub_left (min_le_left x B₀) a) (le_refl 0)
  have hy : max (b - y) 0 ≤ max (b - min y B₁) 0 :=
    max_le_max (sub_le_sub_left (min_le_left y B₁) b) (le_refl 0)
  linarith

/-- **Bounded-Box Truncation Invariance**:
The edge-covering inequality `U_X(x, y) ≥ min_{e ∈ E} H_{a_e, b_e, r}(x, y)` holds for all
`x ≥ 0, y ≥ 0` if and only if it holds on the compact rectangle
`[0, H_{X_0}] × [0, H_{X_1}]`. -/
theorem covering_iff_bounded_box {idx : Type*} [Fintype idx] [DecidableEq idx]
    {ι : Type*} {X : BinaryExperiment idx} (hX : X.NonOrthogonal)
    (uY : ℝ → ℝ → ℝ) (E : Finset ι) (hE : E.Nonempty)
    (a b : ι → ℝ) (r : ℝ) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      experimentEnvelope X x y ≥
        E.inf' hE (fun e => edgePenaltyKernel uY (a e) (b e) r x y)) ↔
    (∀ x ∈ Set.Icc (0 : ℝ) (minPosNegLog X.state0 X.h0.1),
     ∀ y ∈ Set.Icc (0 : ℝ) (minPosNegLog X.state1 X.h1.1),
      experimentEnvelope X x y ≥
        E.inf' hE (fun e => edgePenaltyKernel uY (a e) (b e) r x y)) := by
  constructor
  · intro hall x hx y hy
    exact hall x y hx.1 hy.1
  · intro hbox x y hx hy
    let HX0 := minPosNegLog X.state0 X.h0.1
    let HX1 := minPosNegLog X.state1 X.h1.1
    have hHX0_nn : 0 ≤ HX0 := minPosNegLog_nonneg_of_state X.h0
    have hHX1_nn : 0 ≤ HX1 := minPosNegLog_nonneg_of_state X.h1
    have hx' : min x HX0 ∈ Set.Icc (0 : ℝ) HX0 := ⟨le_min hx hHX0_nn, min_le_right x HX0⟩
    have hy' : min y HX1 ∈ Set.Icc (0 : ℝ) HX1 := ⟨le_min hy hHX1_nn, min_le_right y HX1⟩
    rw [← experimentEnvelope_min_trunc_eq hX x y]
    refine le_trans ?_ (hbox (min x HX0) hx' (min y HX1) hy')
    obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.exists_mem_eq_inf' hE
      (fun e => edgePenaltyKernel uY (a e) (b e) r (min x HX0) (min y HX1))
    rw [he₀_eq]
    exact le_trans (Finset.inf'_le _ he₀)
      (edgePenaltyKernel_le_min_trunc uY (a e₀) (b e₀) r x y HX0 HX1)

/-- **`λ`-Contraction Strict Positive Margin Theorem**:
If `X` is non-orthogonal with disjoint supports (`g_X(0, 0) > 0`), `r > 0`, and an edge
configuration `(a_e, b_e)_{e ∈ E}` satisfies `U_X(x, y) ≥ min_{e ∈ E} H_{a_e, b_e, r}(x, y)`
for all `x, y ≥ 0`, then for every `λ ∈ (0, 1)` the rescaled configuration
`(λ r, λ a_e, λ b_e)` achieves a uniform strictly positive margin `(1 - λ) g_X(0, 0) > 0`
across the entire quadrant `x ≥ 0, y ≥ 0`. -/
theorem lambda_scaling_strict_margin {idx : Type*} [Fintype idx] [DecidableEq idx]
    {ι : Type*} {X : BinaryExperiment idx}
    (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal)
    (uY : ℝ → ℝ → ℝ) (E : Finset ι) (hE : E.Nonempty)
    (a b : ι → ℝ) {r lam : ℝ} (_hr : 0 < r) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hcov : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      experimentEnvelope X x y ≥
        E.inf' hE (fun e => edgePenaltyKernel uY (a e) (b e) r x y)) :
    0 < (1 - lam) * experimentSpectralFn X (0, 0) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      experimentEnvelope X x y ≥
        E.inf' hE (fun e =>
          edgePenaltyKernel uY (lam * a e) (lam * b e) (lam * r) x y) +
        (1 - lam) * experimentSpectralFn X (0, 0) := by
  have hg0_pos : 0 < experimentSpectralFn X (0, 0) :=
    experimentSpectralFn_zero_pos hX_disj hX_non
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  refine ⟨mul_pos h1lam_pos hg0_pos, ?_⟩
  intro x y hx hy
  obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.exists_mem_eq_inf' hE
    (fun e => edgePenaltyKernel uY (a e) (b e) r x y)
  have hscale_e₀ : edgePenaltyKernel uY (lam * a e₀) (lam * b e₀) (lam * r) x y ≤
      lam * edgePenaltyKernel uY (a e₀) (b e₀) r x y := by
    unfold edgePenaltyKernel
    have hdiv_a : (lam * a e₀) / (lam * r) = a e₀ / r :=
      mul_div_mul_left (a e₀) r hlam.1.ne'
    have hdiv_b : (lam * b e₀) / (lam * r) = b e₀ / r :=
      mul_div_mul_left (b e₀) r hlam.1.ne'
    rw [hdiv_a, hdiv_b]
    have hpa := posPart_scale_le (le_of_lt hlam.1) (le_of_lt hlam.2) hx (a := a e₀)
    have hpb := posPart_scale_le (le_of_lt hlam.1) (le_of_lt hlam.2) hy (a := b e₀)
    linarith
  have hinf_le : E.inf' hE (fun e =>
      edgePenaltyKernel uY (lam * a e) (lam * b e) (lam * r) x y) ≤
      lam * experimentEnvelope X x y := by
    calc E.inf' hE (fun e => edgePenaltyKernel uY (lam * a e) (lam * b e) (lam * r) x y)
        ≤ edgePenaltyKernel uY (lam * a e₀) (lam * b e₀) (lam * r) x y :=
          Finset.inf'_le _ he₀
      _ ≤ lam * edgePenaltyKernel uY (a e₀) (b e₀) r x y := hscale_e₀
      _ = lam * E.inf' hE (fun e => edgePenaltyKernel uY (a e) (b e) r x y) := by
          rw [← he₀_eq]
      _ ≤ lam * experimentEnvelope X x y :=
          mul_le_mul_of_nonneg_left (hcov x y hx hy) (le_of_lt hlam.1)
  have hU_ge_g0 : experimentSpectralFn X (0, 0) ≤ experimentEnvelope X x y :=
    jointExponentEnvelope_ge_at_zero (experimentSpectralFn_bddAbove hX_non) x y
  have hmargin : (1 - lam) * experimentSpectralFn X (0, 0) ≤
      (1 - lam) * experimentEnvelope X x y :=
    mul_le_mul_of_nonneg_left hU_ge_g0 (le_of_lt h1lam_pos)
  linarith

/-- Strict positivity of `g_Y(1, 1)` whenever `Y` is non-orthogonal with disjoint supports. -/
lemma experimentSpectralFn_one_one_pos {idx : Type*} [Fintype idx] [DecidableEq idx]
    {Y : BinaryExperiment idx} (hY_disj : Y.DisjointSupport) (hY_non : Y.NonOrthogonal) :
    0 < experimentSpectralFn Y (1, 1) := by
  rw [← experimentEnvelope_zero_zero hY_non]
  exact lt_of_lt_of_le (experimentSpectralFn_zero_pos hY_disj hY_non)
    (jointExponentEnvelope_ge_at_zero (experimentSpectralFn_bddAbove hY_non) 0 0)

private lemma finset_inf'_singleton_prod {α β : Type*}
    (i₀ : α) (j₀ : β) (hne : (({i₀} : Finset α) ×ˢ ({j₀} : Finset β)).Nonempty)
    (f : α × β → ℝ) :
    (({i₀} : Finset α) ×ˢ ({j₀} : Finset β)).inf' hne f = f (i₀, j₀) := by
  apply le_antisymm
  · exact Finset.inf'_le f (Finset.mem_product.mpr ⟨Finset.mem_singleton_self i₀,
      Finset.mem_singleton_self j₀⟩)
  · rw [Finset.le_inf'_iff]
    rintro ⟨e1, e2⟩ he
    rcases Finset.mem_product.mp he with ⟨he1, he2⟩
    dsimp only at he1 he2
    rw [Finset.mem_singleton.mp he1, Finset.mem_singleton.mp he2]

/-- **Single-Qubit Pure-Endpoint Reduction Theorem**:
For a single-qubit memory block (`d = 2`) with nonempty active vertex sets `I, J ⊆ Fin 2`
satisfying `|I| + |J| ≤ 2` and zero-minimum-cost normalization `I.inf' hI a = 0`,
`J.inf' hJ b = 0`, the bipartite edge-covering condition at rate `r > 0` holds if and only if
`r ≤ g_X(0, 0) / g_Y(1, 1)`. -/
theorem single_qubit_pure_endpoint_iff {idxX idxY : Type*}
    [Fintype idxX] [DecidableEq idxX] [Fintype idxY] [DecidableEq idxY]
    {X : BinaryExperiment idxX} {Y : BinaryExperiment idxY}
    (hX_non : X.NonOrthogonal) (hY_disj : Y.DisjointSupport) (hY_non : Y.NonOrthogonal)
    (I J : Finset (Fin 2)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hcard : I.card + J.card ≤ 2)
    (a b : Fin 2 → ℝ)
    (ha_min : I.inf' hI a = 0) (hb_min : J.inf' hJ b = 0)
    {r : ℝ} (_hr : 0 < r) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      experimentEnvelope X x y ≥
        (I ×ˢ J).inf' (hI.product hJ)
          (fun e => edgePenaltyKernel (experimentEnvelope Y) (a e.1) (b e.2) r x y)) ↔
    r ≤ experimentSpectralFn X (0, 0) / experimentSpectralFn Y (1, 1) := by
  have hI_ge1 : 1 ≤ I.card := Finset.Nonempty.card_pos hI
  have hJ_ge1 : 1 ≤ J.card := Finset.Nonempty.card_pos hJ
  have hI_eq1 : I.card = 1 := by omega
  have hJ_eq1 : J.card = 1 := by omega
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hI_eq1
  obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hJ_eq1
  simp only [Finset.inf'_singleton] at ha_min hb_min
  have hgY11_pos : 0 < experimentSpectralFn Y (1, 1) :=
    experimentSpectralFn_one_one_pos hY_disj hY_non
  have hkernel_eval : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      ((({i₀} : Finset (Fin 2)) ×ˢ ({j₀} : Finset (Fin 2))).inf' (hI.product hJ)
        (fun e => edgePenaltyKernel (experimentEnvelope Y) (a e.1) (b e.2) r x y)) =
      r * experimentSpectralFn Y (1, 1) := by
    intro x y hx hy
    rw [finset_inf'_singleton_prod i₀ j₀ (hI.product hJ)
      (fun e => edgePenaltyKernel (experimentEnvelope Y) (a e.1) (b e.2) r x y),
      ha_min, hb_min]
    unfold edgePenaltyKernel
    rw [zero_sub, zero_sub, zero_div, posPart_eq_zero_of_nonpos (neg_nonpos.mpr hx),
      posPart_eq_zero_of_nonpos (neg_nonpos.mpr hy), zero_add, zero_add,
      experimentEnvelope_zero_zero hY_non]
  constructor
  · intro hall
    let HX0 := minPosNegLog X.state0 X.h0.1
    let HX1 := minPosNegLog X.state1 X.h1.1
    have hHX0_nn : 0 ≤ HX0 := minPosNegLog_nonneg_of_state X.h0
    have hHX1_nn : 0 ≤ HX1 := minPosNegLog_nonneg_of_state X.h1
    have h_at := hall HX0 HX1 hHX0_nn hHX1_nn
    rw [hkernel_eval hHX0_nn hHX1_nn, experimentEnvelope_at_minPosNegLog hX_non] at h_at
    exact (le_div_iff₀ hgY11_pos).mpr h_at
  · intro hr_le x y hx hy
    rw [hkernel_eval hx hy]
    have hmul : r * experimentSpectralFn Y (1, 1) ≤ experimentSpectralFn X (0, 0) :=
      (le_div_iff₀ hgY11_pos).mp hr_le
    exact le_trans hmul
      (jointExponentEnvelope_ge_at_zero (experimentSpectralFn_bddAbove hX_non) x y)

end BlockDiagMemory
