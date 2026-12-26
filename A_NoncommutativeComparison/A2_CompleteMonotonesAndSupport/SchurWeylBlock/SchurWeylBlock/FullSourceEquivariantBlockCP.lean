module

public import SchurWeylBlock.Basic

/-!
# Pillar II: Full-Source Schur-Weyl Multiplicity-Block Equivariant Extraction, Subunital Bound, and Commutativity Preservation

This module proves the general finite-dimensional full-source equivariant block extraction theorem,
resolving the single-sector obstruction established in Pillar I:

1. **`EquivariantBlockExtractionData`**:
   - Parameterizes an arbitrary sample family `Sample`, source operator family `R(X) ∈ M_{D_src}(ℂ)`,
     bipartite target factors `pi_mu(X) ∈ M_{d_mu}(ℂ)` and `pi_nu(X) ∈ M_{d_nu}(ℂ)`, and a finite
     sector family `Sector` with source multiplicity `N_mult β` and target CG multiplicity `l_mult β`;
   - **Minimal Multiplicity Threshold**: requires only `0 < N_mult β` (`N_β ≥ 1`) on active target
     sectors (`0 < l_mult β`), **never** requiring `N_mult β ≥ l_mult β`;
   - Pairwise orthonormal source intertwiners `J_{β, r}` (`R(X) J_{β, r} = J_{β, r} pi_sector(β, X)`)
     and complete pairwise orthonormal target CG intertwiners `W_{β, a}`
     (`∑_{β, a} W_{β, a} W_{β, a}ᴴ = I`, `(pi_mu(X) ⊗ pi_nu(X)) W_{β, a} = W_{β, a} pi_sector(β, X)`).
2. **Explicit Multiplicity-Averaged Kraus CP Extraction `blockExtractCP D s`** (`K_{β,a,r} = √(s/N_β) W_{β,a} J_{β,r}ᴴ`):
   - **(a) Exact Simultaneous Bipartite Output**: for `s ≥ 0` and **every** `X ∈ Sample`
     (in particular simultaneously for any binary pair `P, Q`), `B_s(R(X)) = s • (pi_mu(X) ⊗ pi_nu(X))`;
   - **(b) Exact Adjoint Effect Formula & `N_β ≥ 1` Loewner Dominance Sufficiency**:
     `B_s*(I) = ∑_β (s l_β / N_β) Π_β^src` with orthogonal self-adjoint idempotent source projections
     `Π_β^src = ∑_r J_{β, r} J_{β, r}ᴴ` satisfying `∑_β Π_β^src ≼ I`, yielding `0 ≼ B_s*(I) ≼ η I`
     whenever `0 ≤ s`, `0 ≤ η`, and `∀ β, 0 < l_β → s * l_β ≤ η * N_β` (as well as explicit strictly
     positive feasible step sizes `s > 0` whenever `η > 0`);
   - **(c) Cofactor-Effect Weighted Partial-Trace Scaling Law**:
     `Tr_ν((I_{d_μ} ⊗ M) B_s(R(X))) = (s * Tr(pi_nu(X) M)) • pi_mu(X)` for arbitrary `M`, and when
     `0 ≼ M ≼ I_{d_ν}`, the composite map `weightedBlockExtractCP` is itself a `KrausCPMap` obeying
     `0 ≼ Φ_M*(I) ≼ η I_{D_src}`;
   - **(d) Reducing-Subspace Adjoint Intertwining & Reference-State Commutativity Preservation**:
     if `R(Q)` is Hermitian at a reference point `Q ∈ Sample` (without assuming `R` arises from a
     unitary group or invertible closure), then `J_{β, r}ᴴ R(Q) = pi_sector(β, Q) J_{β, r}ᴴ` and
     `[Π_β^src, R(Q)] = 0` hold automatically; if moreover `pi_mu(Q)` and `pi_nu(Q)` are Hermitian,
     every cofactor effect `M` commuting with `pi_nu(Q)` pulls back to a source effect
     `E_M = B_s*(I_{d_μ} ⊗ M)` commuting with `R(Q)`: `E_M * R(Q) = R(Q) * E_M`;
   - **(e) Multi-Branch Quantum Instrument & Trace-Preserving `CPTP` Completion**:
     for any finite collection of extraction branches with total dominance bound `∑_k η_k ≤ 1`, the aggregate
     effect `E_tot = ∑_k B^{(k)*}(I)` satisfies `0 ≼ E_tot ≼ I` and `[E_tot, R(Q)] = 0`, and admits
     an explicit finite-Kraus trace-preserving completion `completedInstrumentCPTP` via the residual
     PSD effect `I - E_tot ≽ 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SchurWeylBlock.FullSourceEquivariantCP

open Matrix BigOperators SchurWeylBlock
open scoped ComplexConjugate

/-! ## 1. General Full-Source Equivariant Multiplicity-Block Extraction Data -/

/-- General finite-dimensional Schur-Weyl multiplicity-block equivariant extraction datum.
Crucially, source multiplicity positivity `0 < N_mult β` is required **only** on active target
sectors `0 < l_mult β` (never `N_mult β ≥ l_mult β`). -/
structure EquivariantBlockExtractionData where
  /-- Arbitrary sample index set `𝒳` (e.g. `{P, Q}` or the positive-definite cone). -/
  Sample : Type
  /-- Finite source Hilbert-space basis index type. -/
  D_src : Type
  /-- Finite first-factor target basis index type. -/
  d_mu : Type
  /-- Finite second-factor (cofactor) target basis index type. -/
  d_nu : Type
  /-- Finite sector label type `β`. -/
  Sector : Type
  /-- Finite sector representation basis index type `d_β`. -/
  d_sector : Sector → Type
  [instFintypeSrc : Fintype D_src]
  [instDecEqSrc : DecidableEq D_src]
  [instFintypeMu : Fintype d_mu]
  [instDecEqMu : DecidableEq d_mu]
  [instFintypeNu : Fintype d_nu]
  [instDecEqNu : DecidableEq d_nu]
  [instFintypeSector : Fintype Sector]
  [instDecEqSector : DecidableEq Sector]
  [instFintypeDSector : ∀ β, Fintype (d_sector β)]
  [instDecEqDSector : ∀ β, DecidableEq (d_sector β)]
  /-- Source matrix family `R : 𝒳 → M_{D_src}(ℂ)`. -/
  R : Sample → Matrix D_src D_src ℂ
  /-- First target factor matrix family `π_μ : 𝒳 → M_{d_μ}(ℂ)`. -/
  pi_mu : Sample → Matrix d_mu d_mu ℂ
  /-- Second target factor matrix family `π_ν : 𝒳 → M_{d_ν}(ℂ)`. -/
  pi_nu : Sample → Matrix d_nu d_nu ℂ
  /-- Irreducible/sector representation family `π_β : 𝒳 → M_{d_β}(ℂ)`. -/
  pi_sector : (β : Sector) → Sample → Matrix (d_sector β) (d_sector β) ℂ
  /-- Target Clebsch–Gordan multiplicity `l_β`. -/
  l_mult : Sector → ℕ
  /-- Source multiplicity `N_β`. -/
  N_mult : Sector → ℕ
  /-- Minimal source multiplicity positivity `N_β ≥ 1` on active target sectors `l_β > 0`. -/
  hN_pos_of_active : ∀ β : Sector, 0 < l_mult β → 0 < N_mult β
  /-- Source isometric intertwiners `J_{β, r} : ℂ^{d_β} → ℂ^{D_src}` (`r ∈ Fin N_β`). -/
  J : (β : Sector) → Fin (N_mult β) → Matrix D_src (d_sector β) ℂ
  /-- Target Clebsch–Gordan isometric intertwiners `W_{β, a} : ℂ^{d_β} → ℂ^{d_μ} ⊗ ℂ^{d_ν}`. -/
  W : (β : Sector) → Fin (l_mult β) → Matrix (d_mu × d_nu) (d_sector β) ℂ
  /-- Source isometry law `J_{β, r}ᴴ J_{β, r} = I_{d_β}`. -/
  J_isometry : ∀ (β : Sector) (r : Fin (N_mult β)), (J β r)ᴴ * J β r = 1
  /-- Source orthogonality within the same sector `r₁ ≠ r₂ → J_{β, r₁}ᴴ J_{β, r₂} = 0`. -/
  J_orth_same : ∀ (β : Sector) (r₁ r₂ : Fin (N_mult β)), r₁ ≠ r₂ → (J β r₁)ᴴ * J β r₂ = 0
  /-- Source orthogonality across distinct sectors `β₁ ≠ β₂ → J_{β₁, r₁}ᴴ J_{β₂, r₂} = 0`. -/
  J_orth_diff : ∀ (β₁ β₂ : Sector) (r₁ : Fin (N_mult β₁)) (r₂ : Fin (N_mult β₂)),
    β₁ ≠ β₂ → (J β₁ r₁)ᴴ * J β₂ r₂ = 0
  /-- Source intertwining identity `R(X) J_{β, r} = J_{β, r} π_β(X)`. -/
  J_intertwine : ∀ (β : Sector) (r : Fin (N_mult β)) (X : Sample),
    R X * J β r = J β r * pi_sector β X
  /-- Target CG isometry law `W_{β, a}ᴴ W_{β, a} = I_{d_β}`. -/
  W_isometry : ∀ (β : Sector) (a : Fin (l_mult β)), (W β a)ᴴ * W β a = 1
  /-- Target CG orthogonality within the same sector `a₁ ≠ a₂ → W_{β, a₁}ᴴ W_{β, a₂} = 0`. -/
  W_orth_same : ∀ (β : Sector) (a₁ a₂ : Fin (l_mult β)), a₁ ≠ a₂ → (W β a₁)ᴴ * W β a₂ = 0
  /-- Target CG orthogonality across distinct sectors `β₁ ≠ β₂ → W_{β₁, a₁}ᴴ W_{β₂, a₂} = 0`. -/
  W_orth_diff : ∀ (β₁ β₂ : Sector) (a₁ : Fin (l_mult β₁)) (a₂ : Fin (l_mult β₂)),
    β₁ ≠ β₂ → (W β₁ a₁)ᴴ * W β₂ a₂ = 0
  /-- Target space resolution of the identity `∑_β ∑_a W_{β, a} W_{β, a}ᴴ = I_{d_μ × d_ν}`. -/
  W_complete : ∑ β : Sector, ∑ a : Fin (l_mult β), W β a * (W β a)ᴴ = 1
  /-- Target CG intertwining identity `(π_μ(X) ⊗ π_ν(X)) W_{β, a} = W_{β, a} π_β(X)`. -/
  W_intertwine : ∀ (β : Sector) (a : Fin (l_mult β)) (X : Sample),
    (pi_mu X ⊗ₘ pi_nu X) * W β a = W β a * pi_sector β X

attribute [instance]
  EquivariantBlockExtractionData.instFintypeSrc
  EquivariantBlockExtractionData.instDecEqSrc
  EquivariantBlockExtractionData.instFintypeMu
  EquivariantBlockExtractionData.instDecEqMu
  EquivariantBlockExtractionData.instFintypeNu
  EquivariantBlockExtractionData.instDecEqNu
  EquivariantBlockExtractionData.instFintypeSector
  EquivariantBlockExtractionData.instDecEqSector
  EquivariantBlockExtractionData.instFintypeDSector
  EquivariantBlockExtractionData.instDecEqDSector

namespace EquivariantBlockExtractionData

variable (D : EquivariantBlockExtractionData)

/-! ## 2. Source Sector Projections and Explicit Multiplicity-Block Kraus CP Map -/

/-- Source isotypic projection `Π_β^src = ∑_{r=1}^{N_β} J_{β, r} J_{β, r}ᴴ ∈ M_{D_src}(ℂ)`. -/
def srcSectorProj (β : D.Sector) : Matrix D.D_src D.D_src ℂ :=
  ∑ r : Fin (D.N_mult β), D.J β r * (D.J β r)ᴴ

/-- Total active/modeled source subspace projection `Π_tot^src = ∑_β Π_β^src`. -/
def totalSrcProj : Matrix D.D_src D.D_src ℂ :=
  ∑ β : D.Sector, D.srcSectorProj β

lemma srcSectorProj_isHermitian (β : D.Sector) : (D.srcSectorProj β).IsHermitian := by
  dsimp [srcSectorProj, Matrix.IsHermitian]
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp

lemma srcSectorProj_idempotent (β : D.Sector) :
    D.srcSectorProj β * D.srcSectorProj β = D.srcSectorProj β := by
  dsimp [srcSectorProj]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Matrix.mul_sum]
  rw [Finset.sum_eq_single r₁]
  · calc (D.J β r₁ * (D.J β r₁)ᴴ) * (D.J β r₁ * (D.J β r₁)ᴴ)
        = D.J β r₁ * ((D.J β r₁)ᴴ * D.J β r₁) * (D.J β r₁)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = D.J β r₁ * (D.J β r₁)ᴴ := by rw [D.J_isometry β r₁, Matrix.mul_one]
  · intro r₂ _ hr₂
    have hne : r₁ ≠ r₂ := Ne.symm hr₂
    calc (D.J β r₁ * (D.J β r₁)ᴴ) * (D.J β r₂ * (D.J β r₂)ᴴ)
        = D.J β r₁ * ((D.J β r₁)ᴴ * D.J β r₂) * (D.J β r₂)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [D.J_orth_same β r₁ r₂ hne, Matrix.mul_zero, Matrix.zero_mul]
  · intro hr₁; exact absurd (Finset.mem_univ r₁) hr₁

lemma srcSectorProj_orth {β₁ β₂ : D.Sector} (hβ : β₁ ≠ β₂) :
    D.srcSectorProj β₁ * D.srcSectorProj β₂ = 0 := by
  dsimp [srcSectorProj]
  rw [Matrix.sum_mul]
  refine Finset.sum_eq_zero fun r₁ _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_eq_zero fun r₂ _ => ?_
  calc (D.J β₁ r₁ * (D.J β₁ r₁)ᴴ) * (D.J β₂ r₂ * (D.J β₂ r₂)ᴴ)
      = D.J β₁ r₁ * ((D.J β₁ r₁)ᴴ * D.J β₂ r₂) * (D.J β₂ r₂)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [D.J_orth_diff β₁ β₂ r₁ r₂ hβ, Matrix.mul_zero, Matrix.zero_mul]

lemma srcSectorProj_isPSD (β : D.Sector) : IsPSD (D.srcSectorProj β) :=
  (isPSD_and_le_one_of_proj (D.srcSectorProj_isHermitian β) (D.srcSectorProj_idempotent β)).1

lemma totalSrcProj_isHermitian : D.totalSrcProj.IsHermitian := by
  dsimp [totalSrcProj, Matrix.IsHermitian]
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun β _ => (D.srcSectorProj_isHermitian β).eq

lemma totalSrcProj_idempotent : D.totalSrcProj * D.totalSrcProj = D.totalSrcProj := by
  dsimp [totalSrcProj]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun β₁ _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single β₁]
  · exact D.srcSectorProj_idempotent β₁
  · intro β₂ _ hβ₂
    exact D.srcSectorProj_orth (Ne.symm hβ₂)
  · intro hβ₁; exact absurd (Finset.mem_univ β₁) hβ₁

/-- Automatic Loewner upper bound `∑_β Π_β^src ≼ I_{D_src}` derived purely from pairwise
orthonormal source isometries. -/
theorem totalSrcProj_le_one : LoewnerLE D.totalSrcProj 1 :=
  (isPSD_and_le_one_of_proj D.totalSrcProj_isHermitian D.totalSrcProj_idempotent).2

/-- Explicit finite-Kraus completely positive extraction map `B_s` with Kraus operators
`K_{β, a, r} = √(s / N_β) W_{β, a} J_{β, r}ᴴ`. -/
def blockExtractCP (s : ℝ) : KrausCPMap D.D_src (D.d_mu × D.d_nu) where
  ι := Σ β : D.Sector, Fin (D.l_mult β) × Fin (D.N_mult β)
  instFintype := inferInstance
  kraus idx :=
    (((Real.sqrt (s / (D.N_mult idx.1 : ℝ)) : ℝ) : ℂ)) •
      (D.W idx.1 idx.2.1 * (D.J idx.1 idx.2.2)ᴴ)

/-! ## 3. Core Property (a): Simultaneous Exact Bipartite Output Across All Samples -/

private lemma sum_fin_eq_zero_of_eq_zero {M : Type*} [AddCommMonoid M] {n : ℕ}
    (hn : n = 0) (f : Fin n → M) : ∑ i : Fin n, f i = 0 :=
  Finset.sum_eq_zero fun i _ => Fin.elim0 (hn ▸ i)

/-- **Core Property (a) — Universal Full-Block Output Identity**:
For `s ≥ 0` and **every** sample `X ∈ Sample` (without requiring `R(X)` to be Hermitian or
invertible), `B_s(R(X)) = s • (π_μ(X) ⊗ π_ν(X))`. -/
theorem blockExtractCP_apply_source {s : ℝ} (hs : 0 ≤ s) (X : D.Sample) :
    (D.blockExtractCP s).apply (D.R X) = (s : ℂ) • (D.pi_mu X ⊗ₘ D.pi_nu X) := by
  change (∑ idx : (Σ β : D.Sector, Fin (D.l_mult β) × Fin (D.N_mult β)),
      ((((Real.sqrt (s / (D.N_mult idx.1 : ℝ)) : ℝ) : ℂ)) •
        (D.W idx.1 idx.2.1 * (D.J idx.1 idx.2.2)ᴴ)) * D.R X *
      ((((Real.sqrt (s / (D.N_mult idx.1 : ℝ)) : ℝ) : ℂ)) •
        (D.W idx.1 idx.2.1 * (D.J idx.1 idx.2.2)ᴴ))ᴴ) =
    (s : ℂ) • (D.pi_mu X ⊗ₘ D.pi_nu X)
  rw [Fintype.sum_sigma]
  have hsector : ∀ β : D.Sector,
      (∑ p : Fin (D.l_mult β) × Fin (D.N_mult β),
        ((((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) •
          (D.W β p.1 * (D.J β p.2)ᴴ)) * D.R X *
        ((((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) •
          (D.W β p.1 * (D.J β p.2)ᴴ))ᴴ) =
      (s : ℂ) • ((D.pi_mu X ⊗ₘ D.pi_nu X) * ∑ a : Fin (D.l_mult β), D.W β a * (D.W β a)ᴴ) := by
    intro β
    rw [Fintype.sum_prod_type]
    by_cases hl : 0 < D.l_mult β
    · have hN : 0 < D.N_mult β := D.hN_pos_of_active β hl
      have hN_ne : (D.N_mult β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
      have hc_sq :
          star (((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) *
            (((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) =
          (s : ℂ) / (D.N_mult β : ℂ) := by
        have hdiv_nn : 0 ≤ s / (D.N_mult β : ℝ) := div_nonneg hs (Nat.cast_nonneg _)
        simp only [Complex.star_def, Complex.conj_ofReal]
        norm_cast
        exact Real.mul_self_sqrt hdiv_nn
      have hinner : ∀ (a : Fin (D.l_mult β)) (r : Fin (D.N_mult β)),
          (((((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) • (D.W β a * (D.J β r)ᴴ)) * D.R X *
            ((((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) • (D.W β a * (D.J β r)ᴴ))ᴴ) =
          ((s : ℂ) / (D.N_mult β : ℂ)) •
            ((D.pi_mu X ⊗ₘ D.pi_nu X) * (D.W β a * (D.W β a)ᴴ)) := fun a r => by
        rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc_sq]
        congr 1
        calc D.W β a * (D.J β r)ᴴ * D.R X * (D.J β r * (D.W β a)ᴴ)
            = D.W β a * (D.J β r)ᴴ * (D.R X * D.J β r) * (D.W β a)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = D.W β a * ((D.J β r)ᴴ * D.J β r) * D.pi_sector β X * (D.W β a)ᴴ := by
                rw [D.J_intertwine β r X]
                simp only [Matrix.mul_assoc]
          _ = (D.W β a * D.pi_sector β X) * (D.W β a)ᴴ := by
                rw [D.J_isometry β r, Matrix.mul_one]
          _ = ((D.pi_mu X ⊗ₘ D.pi_nu X) * D.W β a) * (D.W β a)ᴴ := by
                rw [← D.W_intertwine β a X]
          _ = (D.pi_mu X ⊗ₘ D.pi_nu X) * (D.W β a * (D.W β a)ᴴ) := by
                simp only [Matrix.mul_assoc]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_div_cancel₀ _ hN_ne]
      rw [← Finset.smul_sum, ← Matrix.mul_sum]
    · have hl0 : D.l_mult β = 0 := Nat.eq_zero_of_not_pos hl
      rw [sum_fin_eq_zero_of_eq_zero hl0, sum_fin_eq_zero_of_eq_zero hl0,
        Matrix.mul_zero, smul_zero]
  simp_rw [hsector, ← Finset.smul_sum, ← Matrix.mul_sum, D.W_complete, Matrix.mul_one]

/-- **Binary Experiment Simultaneous Extraction Corollary**:
For any pair of sample points `(P, Q)` (e.g. a non-commuting binary quantum statistical experiment),
the **same** completely positive map `B_s = D.blockExtractCP s` simultaneously outputs
`s • (π_μ(P) ⊗ π_ν(P))` on `R(P)` and `s • (π_μ(Q) ⊗ π_ν(Q))` on `R(Q)`. -/
theorem blockExtractCP_simultaneous_pair {s : ℝ} (hs : 0 ≤ s) (P Q : D.Sample) :
    (D.blockExtractCP s).apply (D.R P) = (s : ℂ) • (D.pi_mu P ⊗ₘ D.pi_nu P) ∧
      (D.blockExtractCP s).apply (D.R Q) = (s : ℂ) • (D.pi_mu Q ⊗ₘ D.pi_nu Q) :=
  ⟨D.blockExtractCP_apply_source hs P, D.blockExtractCP_apply_source hs Q⟩

/-! ## 4. Core Property (b): Exact Adjoint Effect Formula & `N_β ≥ 1` Dominance Sufficiency -/

/-- **Core Property (b.1) — Exact Adjoint Identity Formula**:
For `s ≥ 0`, `(B_s)*(I) = ∑_β (s * l_β / N_β) • Π_β^src`. -/
theorem blockExtractCP_dual_one {s : ℝ} (hs : 0 ≤ s) :
    (D.blockExtractCP s).dual 1 =
      ∑ β : D.Sector, (((s * (D.l_mult β : ℝ) / (D.N_mult β : ℝ) : ℝ) : ℂ)) • D.srcSectorProj β := by
  let I_tgt : Matrix (D.d_mu × D.d_nu) (D.d_mu × D.d_nu) ℂ := 1
  change (∑ idx : (Σ β : D.Sector, Fin (D.l_mult β) × Fin (D.N_mult β)),
      ((((Real.sqrt (s / (D.N_mult idx.1 : ℝ)) : ℝ) : ℂ)) •
        (D.W idx.1 idx.2.1 * (D.J idx.1 idx.2.2)ᴴ))ᴴ * I_tgt *
      ((((Real.sqrt (s / (D.N_mult idx.1 : ℝ)) : ℝ) : ℂ)) •
        (D.W idx.1 idx.2.1 * (D.J idx.1 idx.2.2)ᴴ))) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  by_cases hl : 0 < D.l_mult β
  · have hc_sq :
        star (((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) *
          (((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) =
        (((s / (D.N_mult β : ℝ) : ℝ) : ℂ)) := by
      have hdiv_nn : 0 ≤ s / (D.N_mult β : ℝ) := div_nonneg hs (Nat.cast_nonneg _)
      simp only [Complex.star_def, Complex.conj_ofReal]
      norm_cast
      exact Real.mul_self_sqrt hdiv_nn
    have hinner : ∀ (a : Fin (D.l_mult β)) (r : Fin (D.N_mult β)),
        (((((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) • (D.W β a * (D.J β r)ᴴ))ᴴ * I_tgt *
          ((((Real.sqrt (s / (D.N_mult β : ℝ)) : ℝ) : ℂ)) • (D.W β a * (D.J β r)ᴴ))) =
          (((s / (D.N_mult β : ℝ) : ℝ) : ℂ)) • (D.J β r * (D.J β r)ᴴ) := fun a r => by
      dsimp only [I_tgt]
      rw [Matrix.mul_one, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq]
      congr 1
      calc D.J β r * (D.W β a)ᴴ * (D.W β a * (D.J β r)ᴴ)
          = D.J β r * ((D.W β a)ᴴ * D.W β a) * (D.J β r)ᴴ := by simp only [Matrix.mul_assoc]
        _ = D.J β r * (D.J β r)ᴴ := by rw [D.W_isometry β a, Matrix.mul_one]
    simp_rw [hinner]
    have hsum_r :
        (∑ r : Fin (D.N_mult β),
          (((s / (D.N_mult β : ℝ) : ℝ) : ℂ)) • (D.J β r * (D.J β r)ᴴ)) =
        (((s / (D.N_mult β : ℝ) : ℝ) : ℂ)) • D.srcSectorProj β := by
      rw [← Finset.smul_sum]
      rfl
    simp_rw [hsum_r]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    push_cast
    ring
  · have hl0 : D.l_mult β = 0 := Nat.eq_zero_of_not_pos hl
    rw [sum_fin_eq_zero_of_eq_zero hl0]
    have hzero_coeff : (((s * (D.l_mult β : ℝ) / (D.N_mult β : ℝ) : ℝ) : ℂ)) = 0 := by
      rw [hl0]
      simp
    rw [hzero_coeff, zero_smul]

/-- **Core Property (b.2) — Loewner Subunital Bound Sufficiency under `N_β ≥ 1`**:
Whenever `0 ≤ s`, `0 ≤ η`, and `s * l_β ≤ η * N_β` for every active sector `l_β > 0`,
the adjoint source effect satisfies `0 ≼ B_s*(I) ≼ η • I_{D_src}`. -/
theorem blockExtractCP_subunital_bound {s η : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hdom : ∀ β : D.Sector, 0 < D.l_mult β → s * (D.l_mult β : ℝ) ≤ η * (D.N_mult β : ℝ)) :
    LoewnerLE 0 ((D.blockExtractCP s).dual 1) ∧
      LoewnerLE ((D.blockExtractCP s).dual 1) ((η : ℂ) • 1) := by
  rw [D.blockExtractCP_dual_one hs]
  apply loewner_subunital_of_projections D.srcSectorProj
    (fun β => s * (D.l_mult β : ℝ) / (D.N_mult β : ℝ)) η
    D.srcSectorProj_isPSD D.totalSrcProj_le_one
  · intro β
    exact div_nonneg (mul_nonneg hs (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · intro β
    by_cases hl : 0 < D.l_mult β
    · have hN_pos : (0 : ℝ) < (D.N_mult β : ℝ) := Nat.cast_pos.mpr (D.hN_pos_of_active β hl)
      exact (div_le_iff₀ hN_pos).mpr (hdom β hl)
    · have hl0 : D.l_mult β = 0 := Nat.eq_zero_of_not_pos hl
      simp [hl0, hη]
  · exact hη

/-- **Strict Feasibility from `N_β ≥ 1` Alone**:
Because `N_β ≥ 1` on every active sector `l_β > 0`, for any strictly positive scale bound `η > 0`,
the explicit scale `s = η / (1 + ∑_β l_β) > 0` unconditionally satisfies both `0 < s ≤ η`
and `0 ≼ B_s*(I) ≼ η • I_{D_src}` — without ever requiring `N_β ≥ l_β`. -/
theorem exists_pos_scale_satisfying_subunital {η : ℝ} (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ s ≤ η ∧
      LoewnerLE 0 ((D.blockExtractCP s).dual 1) ∧
      LoewnerLE ((D.blockExtractCP s).dual 1) ((η : ℂ) • 1) := by
  let denom : ℝ := 1 + ∑ β : D.Sector, (D.l_mult β : ℝ)
  have hsum_nn : 0 ≤ ∑ β : D.Sector, (D.l_mult β : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdenom_ge : 1 ≤ denom := by dsimp [denom]; linarith
  have hdenom_pos : 0 < denom := lt_of_lt_of_le zero_lt_one hdenom_ge
  let s : ℝ := η / denom
  have hs_pos : 0 < s := div_pos hη hdenom_pos
  have hs_le : s ≤ η := div_le_self (le_of_lt hη) hdenom_ge
  have hdom : ∀ β : D.Sector, 0 < D.l_mult β → s * (D.l_mult β : ℝ) ≤ η * (D.N_mult β : ℝ) := by
    intro β hl
    have hN1 : (1 : ℝ) ≤ (D.N_mult β : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (D.hN_pos_of_active β hl)
    have hl_le : (D.l_mult β : ℝ) ≤ denom := by
      have hle_sum : (D.l_mult β : ℝ) ≤ ∑ b : D.Sector, (D.l_mult b : ℝ) :=
        Finset.single_le_sum (fun b _ => Nat.cast_nonneg (D.l_mult b)) (Finset.mem_univ β)
      dsimp [denom]; linarith
    calc s * (D.l_mult β : ℝ)
        = η * ((D.l_mult β : ℝ) / denom) := by dsimp [s]; ring
      _ ≤ η * 1 := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hη)
          exact (div_le_one hdenom_pos).mpr hl_le
      _ ≤ η * (D.N_mult β : ℝ) := mul_le_mul_of_nonneg_left hN1 (le_of_lt hη)
  have hloew := D.blockExtractCP_subunital_bound (le_of_lt hs_pos) (le_of_lt hη) hdom
  exact ⟨s, hs_pos, hs_le, hloew.1, hloew.2⟩

/-! ## 5. Core Property (c): Cofactor-Effect Weighted Partial-Trace Scaling & Composite CP Map -/

/-- **Core Property (c.1) — Cofactor-Weighted Partial-Trace Scaling Law**:
For `s ≥ 0`, every sample `X ∈ Sample`, and **any** matrix `M ∈ M_{d_ν}(ℂ)`,
`Tr_ν((I_{d_μ} ⊗ M) B_s(R(X))) = (s * Tr(π_ν(X) M)) • π_μ(X)`. -/
theorem cofactor_weighted_partialTrace_identity {s : ℝ} (hs : 0 ≤ s)
    (M : Matrix D.d_nu D.d_nu ℂ) (X : D.Sample) :
    partialTraceRight (((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M) *
        (D.blockExtractCP s).apply (D.R X)) =
      ((s : ℂ) * (D.pi_nu X * M).trace) • D.pi_mu X := by
  rw [D.blockExtractCP_apply_source hs X, Matrix.mul_smul, partialTraceRight_smul,
    partialTraceRight_weighted_tensorProd, smul_smul]

/-- Composite completely positive map `A ↦ Tr_ν((I_{d_μ} ⊗ M) B_s(A))` for any PSD cofactor
effect `M`. -/
def weightedBlockExtractCP (s : ℝ) {M : Matrix D.d_nu D.d_nu ℂ} (hM : IsPSD M) :
    KrausCPMap D.D_src D.d_mu :=
  (weightedPartialTraceCP D.d_mu hM).comp (D.blockExtractCP s)

lemma weightedBlockExtractCP_apply (s : ℝ) {M : Matrix D.d_nu D.d_nu ℂ} (hM : IsPSD M)
    (A : Matrix D.D_src D.D_src ℂ) :
    (D.weightedBlockExtractCP s hM).apply A =
      partialTraceRight (((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M) * (D.blockExtractCP s).apply A) := by
  dsimp [weightedBlockExtractCP]
  rw [KrausCPMap.comp_apply, weightedPartialTraceCP_apply]

lemma weightedBlockExtractCP_dual_one (s : ℝ) {M : Matrix D.d_nu D.d_nu ℂ} (hM : IsPSD M) :
    (D.weightedBlockExtractCP s hM).dual 1 =
      (D.blockExtractCP s).dual ((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M) := by
  dsimp [weightedBlockExtractCP]
  rw [KrausCPMap.comp_dual, weightedPartialTraceCP_dual]

/-- **Core Property (c.2) — Composite Cofactor-Weighted CP Map Output & Subunital Bound**:
When `0 ≼ M ≼ I_{d_ν}` and the `N_β ≥ 1` multiplicity dominance condition holds, `weightedBlockExtractCP`
is a genuine `KrausCPMap` simultaneously outputting `(s * Tr(π_ν(X) M)) • π_μ(X)` on every
`R(X)` while obeying `0 ≼ Φ_M*(I) ≼ η • I_{D_src}`. -/
theorem weightedBlockExtractCP_output_and_subunital {s η : ℝ}
    (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hdom : ∀ β : D.Sector, 0 < D.l_mult β → s * (D.l_mult β : ℝ) ≤ η * (D.N_mult β : ℝ))
    {M : Matrix D.d_nu D.d_nu ℂ} (hM_psd : IsPSD M) (hM_le : LoewnerLE M 1) :
    (∀ X : D.Sample,
      (D.weightedBlockExtractCP s hM_psd).apply (D.R X) =
        ((s : ℂ) * (D.pi_nu X * M).trace) • D.pi_mu X) ∧
    LoewnerLE 0 ((D.weightedBlockExtractCP s hM_psd).dual 1) ∧
    LoewnerLE ((D.weightedBlockExtractCP s hM_psd).dual 1) ((η : ℂ) • 1) := by
  refine ⟨fun X => ?_, ?_, ?_⟩
  · rw [D.weightedBlockExtractCP_apply, D.cofactor_weighted_partialTrace_identity hs M X]
  · rw [loewnerLE_zero_iff]
    exact (D.weightedBlockExtractCP s hM_psd).dual_one_isPSD
  · rw [D.weightedBlockExtractCP_dual_one]
    have h1M : LoewnerLE ((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M) 1 := by
      have h := LoewnerLE.one_tensorProd (m := D.d_mu) hM_le
      simpa [tensorProd_one] using h
    have hmono := (D.blockExtractCP s).dual_mono h1M
    exact LoewnerLE.trans hmono (D.blockExtractCP_subunital_bound hs hη hdom).2

/-! ## 6. Core Property (d): Reducing-Subspace Adjoint Intertwining & Commutativity Preservation -/

/-- General reducing-subspace adjoint intertwining lemma:
if `R_Q J = J π_Q` with both `R_Q` and `π_Q` Hermitian (no unitarity or invertibility assumed!),
then taking conjugate transposes immediately yields `Jᴴ R_Q = π_Q Jᴴ`. -/
theorem adjoint_intertwine_of_isHermitian {m n : Type} [Fintype m] [Fintype n]
    {R_Q : Matrix m m ℂ} {π_Q : Matrix n n ℂ} {J : Matrix m n ℂ}
    (hR : R_Q.IsHermitian) (hπ : π_Q.IsHermitian) (hint : R_Q * J = J * π_Q) :
    Jᴴ * R_Q = π_Q * Jᴴ := by
  have h := congr_arg conjTranspose hint
  simpa [conjTranspose_mul, hR.eq, hπ.eq] using h

/-- Automatic Hermiticity of `π_β(Q)` on every non-void source sector `N_β > 0` whenever
`R(Q)` is Hermitian, since `π_β(Q) = J_{β, r}ᴴ R(Q) J_{β, r}`. -/
lemma pi_sector_isHermitian_of_source {Q : D.Sample} (hRQ : (D.R Q).IsHermitian)
    (β : D.Sector) (r : Fin (D.N_mult β)) :
    (D.pi_sector β Q).IsHermitian := by
  have hEq : D.pi_sector β Q = (D.J β r)ᴴ * D.R Q * D.J β r := by
    calc D.pi_sector β Q
        = ((D.J β r)ᴴ * D.J β r) * D.pi_sector β Q := by rw [D.J_isometry β r, Matrix.one_mul]
      _ = (D.J β r)ᴴ * (D.J β r * D.pi_sector β Q) := by simp only [Matrix.mul_assoc]
      _ = (D.J β r)ᴴ * (D.R Q * D.J β r) := by rw [← D.J_intertwine β r Q]
      _ = (D.J β r)ᴴ * D.R Q * D.J β r := by simp only [Matrix.mul_assoc]
  rw [hEq]
  dsimp [Matrix.IsHermitian]
  simp [conjTranspose_mul, Matrix.mul_assoc, hRQ.eq]

/-- **Core Property (d.1) — Source Adjoint Intertwining from `R(Q)` Hermiticity Alone**:
For any reference point `Q ∈ Sample` with `R(Q)` Hermitian, every source isometry `J_{β, r}`
automatically satisfies `J_{β, r}ᴴ R(Q) = π_β(Q) J_{β, r}ᴴ`. -/
theorem source_adjoint_intertwine_ref {Q : D.Sample} (hRQ : (D.R Q).IsHermitian)
    (β : D.Sector) (r : Fin (D.N_mult β)) :
    (D.J β r)ᴴ * D.R Q = D.pi_sector β Q * (D.J β r)ᴴ :=
  adjoint_intertwine_of_isHermitian hRQ (D.pi_sector_isHermitian_of_source hRQ β r)
    (D.J_intertwine β r Q)

/-- **Core Property (d.2) — Source Isotypic Projection Commutativity `[Π_β^src, R(Q)] = 0`**:
Whenever `R(Q)` is Hermitian, every source sector projection `Π_β^src` commutes with `R(Q)`. -/
theorem srcSectorProj_commute_ref {Q : D.Sample} (hRQ : (D.R Q).IsHermitian) (β : D.Sector) :
    D.srcSectorProj β * D.R Q = D.R Q * D.srcSectorProj β := by
  dsimp [srcSectorProj]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc (D.J β r * (D.J β r)ᴴ) * D.R Q
      = D.J β r * ((D.J β r)ᴴ * D.R Q) := by simp only [Matrix.mul_assoc]
    _ = (D.J β r * D.pi_sector β Q) * (D.J β r)ᴴ := by
        rw [D.source_adjoint_intertwine_ref hRQ β r]
        simp only [Matrix.mul_assoc]
    _ = D.R Q * (D.J β r * (D.J β r)ᴴ) := by
        rw [← D.J_intertwine β r Q]
        simp only [Matrix.mul_assoc]

/-- **Core Property (d.3) — Full Pullback Effect Commutativity `[B_s*(I ⊗ M), R(Q)] = 0`**:
If `R(Q)`, `π_μ(Q)`, and `π_ν(Q)` are Hermitian at the reference point `Q ∈ Sample`
(without assuming any group structure or invertibility), then for **every** cofactor matrix
`M ∈ M_{d_ν}(ℂ)` commuting with `π_ν(Q)` (`M * π_ν(Q) = π_ν(Q) * M`), the pulled-back source
effect `E_M = B_s*(I_{d_μ} ⊗ M)` commutes strictly with `R(Q)`:
`E_M * R(Q) = R(Q) * E_M`. -/
theorem pullback_effect_commute_ref (s : ℝ) {Q : D.Sample}
    (hRQ : (D.R Q).IsHermitian)
    (hMuQ : (D.pi_mu Q).IsHermitian)
    (hNuQ : (D.pi_nu Q).IsHermitian)
    (M : Matrix D.d_nu D.d_nu ℂ)
    (hM_comm : M * D.pi_nu Q = D.pi_nu Q * M) :
    (D.blockExtractCP s).dual ((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M) * D.R Q =
      D.R Q * (D.blockExtractCP s).dual ((1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M) := by
  let E_tgt : Matrix (D.d_mu × D.d_nu) (D.d_mu × D.d_nu) ℂ :=
    (1 : Matrix D.d_mu D.d_mu ℂ) ⊗ₘ M
  let T_Q : Matrix (D.d_mu × D.d_nu) (D.d_mu × D.d_nu) ℂ :=
    D.pi_mu Q ⊗ₘ D.pi_nu Q
  have hTQ_H : T_Q.IsHermitian := isHermitian_tensorProd hMuQ hNuQ
  have hET_comm : E_tgt * T_Q = T_Q * E_tgt := by
    dsimp [E_tgt, T_Q]
    rw [tensorProd_mul, tensorProd_mul, Matrix.one_mul, Matrix.mul_one, hM_comm]
  change (∑ idx : (Σ β : D.Sector, Fin (D.l_mult β) × Fin (D.N_mult β)),
      ((D.blockExtractCP s).kraus idx)ᴴ * E_tgt * (D.blockExtractCP s).kraus idx) * D.R Q =
    D.R Q * (∑ idx : (Σ β : D.Sector, Fin (D.l_mult β) × Fin (D.N_mult β)),
      ((D.blockExtractCP s).kraus idx)ᴴ * E_tgt * (D.blockExtractCP s).kraus idx)
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun ⟨β, a, r⟩ _ => ?_
  have hπQ_H : (D.pi_sector β Q).IsHermitian := D.pi_sector_isHermitian_of_source hRQ β r
  have hJ_adj : (D.J β r)ᴴ * D.R Q = D.pi_sector β Q * (D.J β r)ᴴ :=
    D.source_adjoint_intertwine_ref hRQ β r
  have hW_adj : (D.W β a)ᴴ * T_Q = D.pi_sector β Q * (D.W β a)ᴴ :=
    adjoint_intertwine_of_isHermitian hTQ_H hπQ_H (D.W_intertwine β a Q)
  dsimp [blockExtractCP]
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  calc D.J β r * (D.W β a)ᴴ * E_tgt * (D.W β a * (D.J β r)ᴴ) * D.R Q
      = D.J β r * (D.W β a)ᴴ * E_tgt * D.W β a * ((D.J β r)ᴴ * D.R Q) := by
          simp only [Matrix.mul_assoc]
    _ = D.J β r * (D.W β a)ᴴ * E_tgt * (D.W β a * D.pi_sector β Q) * (D.J β r)ᴴ := by
          rw [hJ_adj]; simp only [Matrix.mul_assoc]
    _ = D.J β r * (D.W β a)ᴴ * (E_tgt * T_Q) * D.W β a * (D.J β r)ᴴ := by
          rw [← D.W_intertwine β a Q]; dsimp [T_Q]; simp only [Matrix.mul_assoc]
    _ = D.J β r * ((D.W β a)ᴴ * T_Q) * E_tgt * D.W β a * (D.J β r)ᴴ := by
          rw [hET_comm]; simp only [Matrix.mul_assoc]
    _ = (D.J β r * D.pi_sector β Q) * (D.W β a)ᴴ * E_tgt * (D.W β a * (D.J β r)ᴴ) := by
          rw [hW_adj]; simp only [Matrix.mul_assoc]
    _ = D.R Q * (D.J β r * (D.W β a)ᴴ * E_tgt * (D.W β a * (D.J β r)ᴴ)) := by
          rw [← D.J_intertwine β r Q]; simp only [Matrix.mul_assoc]

/-- Special case `M = I_{d_ν}`: `[B_s*(I), R(Q)] = 0` holds from `(D.R Q).IsHermitian` alone. -/
theorem dual_one_commute_ref {s : ℝ} (hs : 0 ≤ s) {Q : D.Sample}
    (hRQ : (D.R Q).IsHermitian) :
    (D.blockExtractCP s).dual 1 * D.R Q = D.R Q * (D.blockExtractCP s).dual 1 := by
  rw [D.blockExtractCP_dual_one hs, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, D.srcSectorProj_commute_ref hRQ β]

/-- Commutativity of the composite cofactor-weighted CP map's dual identity effect with `R(Q)`. -/
theorem weightedBlockExtractCP_dual_one_commute_ref (s : ℝ) {Q : D.Sample}
    (hRQ : (D.R Q).IsHermitian)
    (hMuQ : (D.pi_mu Q).IsHermitian)
    (hNuQ : (D.pi_nu Q).IsHermitian)
    {M : Matrix D.d_nu D.d_nu ℂ} (hM : IsPSD M)
    (hM_comm : M * D.pi_nu Q = D.pi_nu Q * M) :
    (D.weightedBlockExtractCP s hM).dual 1 * D.R Q =
      D.R Q * (D.weightedBlockExtractCP s hM).dual 1 := by
  rw [D.weightedBlockExtractCP_dual_one]
  exact D.pullback_effect_commute_ref s hRQ hMuQ hNuQ M hM_comm

end EquivariantBlockExtractionData

/-! ## 7. Core Property (e): Multi-Branch Quantum Instrument & Trace-Preserving `CPTP` Completion -/

/-- Isometric left-summand block embedding `M_{d₁}(ℂ) → M_{d₁ ⊕ d₂}(ℂ)`. -/
def sumInlMatrix (d₁ d₂ : Type) [DecidableEq d₁] : Matrix (d₁ ⊕ d₂) d₁ ℂ :=
  fun p j =>
    match p with
    | Sum.inl i => if i = j then 1 else 0
    | Sum.inr _ => 0

/-- Isometric right-summand block embedding `M_{d₂}(ℂ) → M_{d₁ ⊕ d₂}(ℂ)`. -/
def sumInrMatrix (d₁ d₂ : Type) [DecidableEq d₂] : Matrix (d₁ ⊕ d₂) d₂ ℂ :=
  fun p j =>
    match p with
    | Sum.inl _ => 0
    | Sum.inr i => if i = j then 1 else 0

lemma sumInlMatrix_isometry (d₁ d₂ : Type) [Fintype d₁] [Fintype d₂] [DecidableEq d₁] :
    (sumInlMatrix d₁ d₂)ᴴ * sumInlMatrix d₁ d₂ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, sumInlMatrix]
  simp [Matrix.one_apply, eq_comm]

lemma sumInrMatrix_isometry (d₁ d₂ : Type) [Fintype d₁] [Fintype d₂] [DecidableEq d₂] :
    (sumInrMatrix d₁ d₂)ᴴ * sumInrMatrix d₁ d₂ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, sumInrMatrix]
  simp [Matrix.one_apply, eq_comm]

lemma sumInlMatrix_orth_inr (d₁ d₂ : Type) [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] :
    (sumInlMatrix d₁ d₂)ᴴ * sumInrMatrix d₁ d₂ = 0 := by
  ext i j
  simp [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_sum_type, sumInlMatrix, sumInrMatrix]

/-- Single-Kraus CP embedding into the left block of `d₁ ⊕ d₂`. -/
def sumInlCP (d₁ d₂ : Type) [Fintype d₁] [Fintype d₂] [DecidableEq d₁] :
    KrausCPMap d₁ (d₁ ⊕ d₂) where
  ι := Unit
  instFintype := inferInstance
  kraus _ := sumInlMatrix d₁ d₂

/-- Single-Kraus CP embedding into the right block of `d₁ ⊕ d₂`. -/
def sumInrCP (d₁ d₂ : Type) [Fintype d₁] [Fintype d₂] [DecidableEq d₂] :
    KrausCPMap d₂ (d₁ ⊕ d₂) where
  ι := Unit
  instFintype := inferInstance
  kraus _ := sumInrMatrix d₁ d₂

lemma sumInlCP_dual_one (d₁ d₂ : Type) [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] :
    (sumInlCP d₁ d₂).dual 1 = 1 := by
  change (∑ _ : Unit, (sumInlMatrix d₁ d₂)ᴴ * 1 * sumInlMatrix d₁ d₂) = 1
  simp [sumInlMatrix_isometry]

lemma sumInrCP_dual_one (d₁ d₂ : Type) [Fintype d₁] [Fintype d₂] [DecidableEq d₁]
    [DecidableEq d₂] :
    (sumInrCP d₁ d₂).dual 1 = 1 := by
  change (∑ _ : Unit, (sumInrMatrix d₁ d₂)ᴴ * 1 * sumInrMatrix d₁ d₂) = 1
  simp [sumInrMatrix_isometry]

/-- Multi-branch subunital bound & commutativity theorem:
given finitely many CP extraction branches `Φ k : KrausCPMap D_src (d_out k)` (`k : Branch`)
with branch dominance bounds `Φ_k*(I) ≼ η_k • I`, `0 ≤ η_k`, and `∑_k η_k ≤ 1`, their aggregate source
effect `E_tot = ∑_k Φ_k*(I)` satisfies `0 ≼ E_tot ≼ I` (so `IsPSD (1 - E_tot)`), and commutes
with `R_Q` whenever each branch effect commutes with `R_Q`. -/
theorem multiBranch_total_subunital_and_commute
    {Branch D_src : Type} [Fintype Branch] [Fintype D_src] [DecidableEq D_src]
    {d_out : Branch → Type} [∀ k, Fintype (d_out k)] [∀ k, DecidableEq (d_out k)]
    (Φ : ∀ k : Branch, KrausCPMap D_src (d_out k))
    (η : Branch → ℝ)
    (hdom : ∀ k : Branch, LoewnerLE ((Φ k).dual 1) ((η k : ℂ) • 1))
    (hsum_le : ∑ k : Branch, η k ≤ 1)
    (R_Q : Matrix D_src D_src ℂ)
    (hcomm : ∀ k : Branch, (Φ k).dual 1 * R_Q = R_Q * (Φ k).dual 1) :
    let E_tot : Matrix D_src D_src ℂ := ∑ k : Branch, (Φ k).dual 1
    LoewnerLE 0 E_tot ∧
      LoewnerLE E_tot 1 ∧
      IsPSD (1 - E_tot) ∧
      E_tot * R_Q = R_Q * E_tot ∧
      (1 - E_tot) * R_Q = R_Q * (1 - E_tot) := by
  intro E_tot
  have h0 : LoewnerLE 0 E_tot := by
    rw [loewnerLE_zero_iff]
    exact isPSD_sum Finset.univ (fun k => (Φ k).dual 1) fun k _ => (Φ k).dual_one_isPSD
  have hle_sum : LoewnerLE E_tot (((∑ k : Branch, η k : ℝ) : ℂ) • (1 : Matrix D_src D_src ℂ)) := by
    change IsPSD ((((∑ k : Branch, η k : ℝ) : ℂ) • (1 : Matrix D_src D_src ℂ)) -
      ∑ k : Branch, (Φ k).dual 1)
    have hrew : ((((∑ k : Branch, η k : ℝ) : ℂ) • (1 : Matrix D_src D_src ℂ)) -
        ∑ k : Branch, (Φ k).dual 1) =
        ∑ k : Branch, ((η k : ℂ) • (1 : Matrix D_src D_src ℂ) - (Φ k).dual 1) := by
      push_cast
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    rw [hrew]
    exact isPSD_sum Finset.univ _ fun k _ => (hdom k).isPSD_sub
  have hsum_to_one :
      LoewnerLE (((∑ k : Branch, η k : ℝ) : ℂ) • (1 : Matrix D_src D_src ℂ)) 1 := by
    change IsPSD ((1 : Matrix D_src D_src ℂ) -
      (((∑ k : Branch, η k : ℝ) : ℂ) • (1 : Matrix D_src D_src ℂ)))
    have h1 : (1 : Matrix D_src D_src ℂ) -
        (((∑ k : Branch, η k : ℝ) : ℂ) • (1 : Matrix D_src D_src ℂ)) =
        (((1 - ∑ k : Branch, η k : ℝ) : ℂ)) • (1 : Matrix D_src D_src ℂ) := by
      push_cast
      rw [sub_smul, one_smul]
    rw [h1]
    exact isPSD_one.smul_of_nonneg (sub_nonneg.mpr hsum_le)
  have hle1 : LoewnerLE E_tot 1 := LoewnerLE.trans hle_sum hsum_to_one
  have hcomm_tot : E_tot * R_Q = R_Q * E_tot := by
    dsimp [E_tot]
    rw [Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hcomm k
  have hcomm_res : (1 - E_tot) * R_Q = R_Q * (1 - E_tot) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm_tot]
  exact ⟨h0, hle1, hle1.isPSD_sub, hcomm_tot, hcomm_res⟩

/-- Explicit finite-Kraus trace-preserving (`CPTP`) quantum instrument completion of a multi-branch
extraction family `Φ k` with residual PSD effect `1 - ∑_k Φ_k*(I) ≽ 0` and normalized PSD
completion state `ρ₀` (`Tr ρ₀ = 1`):
`A ↦ (⨁_k Φ_k(A)) ⊕ (Tr((I - E_tot) A) • ρ₀)`. -/
def completedInstrumentCPTP
    {Branch D_src d_res : Type}
    [Fintype Branch] [DecidableEq Branch]
    [Fintype D_src] [DecidableEq D_src]
    [Fintype d_res] [DecidableEq d_res]
    {d_out : Branch → Type} [∀ k, Fintype (d_out k)] [∀ k, DecidableEq (d_out k)]
    (Φ : ∀ k : Branch, KrausCPMap D_src (d_out k))
    (hRes : IsPSD ((1 : Matrix D_src D_src ℂ) - ∑ k : Branch, (Φ k).dual 1))
    {ρ₀ : Matrix d_res d_res ℂ} (hρ₀ : IsPSD ρ₀) :
    KrausCPMap D_src ((Σ k : Branch, d_out k) ⊕ d_res) :=
  let mainBranches : KrausCPMap D_src (Σ k : Branch, d_out k) :=
    KrausCPMap.sum (fun k => (blockEmbedCP d_out k).comp (Φ k))
  let liftedMain := (sumInlCP (Σ k : Branch, d_out k) d_res).comp mainBranches
  let residualBranch :=
    (sumInrCP (Σ k : Branch, d_out k) d_res).comp (effectMeasurePrepareCP hRes hρ₀)
  liftedMain.add residualBranch

/-- **Core Property (e) — Exact Multi-Branch `CPTP` Instrument Completion Theorem**:
Whenever `∑_k Φ_k*(I) ≼ I` and `ρ₀` is a normalized PSD state (`IsPSD ρ₀`, `Tr ρ₀ = 1`),
`completedInstrumentCPTP`:
1. Is strictly trace-preserving (`IsTracePreserving` and `dual 1 = 1`);
2. Faithfully embeds every individual extraction branch `Φ_{k₀}(A)` into its orthogonal block
   `(blockEmbedMatrix d_out k₀)ᴴ * ((sumInlMatrix _ _)ᴴ * Ψ(A) * sumInlMatrix _ _) * blockEmbedMatrix d_out k₀ = Φ_{k₀}(A)`;
3. Outputs the exact residual state `Tr((1 - E_tot) A) • ρ₀` on the completion register. -/
theorem completedInstrumentCPTP_isTracePreserving_and_faithful
    {Branch D_src d_res : Type}
    [Fintype Branch] [DecidableEq Branch]
    [Fintype D_src] [DecidableEq D_src]
    [Fintype d_res] [DecidableEq d_res]
    {d_out : Branch → Type} [∀ k, Fintype (d_out k)] [∀ k, DecidableEq (d_out k)]
    (Φ : ∀ k : Branch, KrausCPMap D_src (d_out k))
    (hRes : IsPSD ((1 : Matrix D_src D_src ℂ) - ∑ k : Branch, (Φ k).dual 1))
    {ρ₀ : Matrix d_res d_res ℂ} (hρ₀ : IsPSD ρ₀) (htr₀ : ρ₀.trace = 1) :
    let Ψ := completedInstrumentCPTP Φ hRes hρ₀
    Ψ.dual 1 = 1 ∧
      Ψ.IsTracePreserving ∧
      (∀ (k₀ : Branch) (A : Matrix D_src D_src ℂ),
        (blockEmbedMatrix d_out k₀)ᴴ *
          ((sumInlMatrix (Σ k : Branch, d_out k) d_res)ᴴ *
            Ψ.apply A *
            sumInlMatrix (Σ k : Branch, d_out k) d_res) *
          blockEmbedMatrix d_out k₀ = (Φ k₀).apply A) ∧
      (∀ A : Matrix D_src D_src ℂ,
        (sumInrMatrix (Σ k : Branch, d_out k) d_res)ᴴ *
          Ψ.apply A *
          sumInrMatrix (Σ k : Branch, d_out k) d_res =
        (((1 : Matrix D_src D_src ℂ) - ∑ k : Branch, (Φ k).dual 1) * A).trace • ρ₀) := by
  intro Ψ
  have hdual : Ψ.dual 1 = 1 := by
    dsimp [Ψ, completedInstrumentCPTP]
    rw [KrausCPMap.add_dual, KrausCPMap.comp_dual, KrausCPMap.comp_dual,
      sumInlCP_dual_one, sumInrCP_dual_one, KrausCPMap.sum_dual,
      effectMeasurePrepareCP_dual_one hRes hρ₀ htr₀]
    have hbr : ∀ k : Branch, ((blockEmbedCP d_out k).comp (Φ k)).dual 1 = (Φ k).dual 1 := by
      intro k
      rw [KrausCPMap.comp_dual, blockEmbedCP_dual_one]
    simp_rw [hbr]
    abel
  have hTP : Ψ.IsTracePreserving :=
    (KrausCPMap.isTracePreserving_iff_dual_one Ψ).mpr hdual
  have hInl_apply : ∀ B : Matrix (Σ k : Branch, d_out k) (Σ k : Branch, d_out k) ℂ,
      (sumInlCP (Σ k : Branch, d_out k) d_res).apply B =
        sumInlMatrix (Σ k : Branch, d_out k) d_res * B *
          (sumInlMatrix (Σ k : Branch, d_out k) d_res)ᴴ := fun B => by
    change (∑ _ : Unit, sumInlMatrix _ _ * B * (sumInlMatrix _ _)ᴴ) = _
    simp
  have hInr_apply : ∀ C : Matrix d_res d_res ℂ,
      (sumInrCP (Σ k : Branch, d_out k) d_res).apply C =
        sumInrMatrix (Σ k : Branch, d_out k) d_res * C *
          (sumInrMatrix (Σ k : Branch, d_out k) d_res)ᴴ := fun C => by
    change (∑ _ : Unit, sumInrMatrix _ _ * C * (sumInrMatrix _ _)ᴴ) = _
    simp
  have hBlock_apply : ∀ (k : Branch) (M : Matrix (d_out k) (d_out k) ℂ),
      (blockEmbedCP d_out k).apply M =
        blockEmbedMatrix d_out k * M * (blockEmbedMatrix d_out k)ᴴ := fun k M => by
    change (∑ _ : Unit, blockEmbedMatrix d_out k * M * (blockEmbedMatrix d_out k)ᴴ) = _
    simp
  have hBlock_orth : ∀ {k₁ k₂ : Branch}, k₁ ≠ k₂ →
      (blockEmbedMatrix d_out k₁)ᴴ * blockEmbedMatrix d_out k₂ = 0 := by
    intro k₁ k₂ hne
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, blockEmbedMatrix, Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hk₁ : k' = k₁
    · subst hk₁
      simp [hne]
    · simp [hk₁]
  refine ⟨hdual, hTP, ?_, ?_⟩
  · intro k₀ A
    dsimp [Ψ, completedInstrumentCPTP]
    rw [KrausCPMap.add_apply, KrausCPMap.comp_apply, KrausCPMap.comp_apply,
      hInl_apply, hInr_apply, Matrix.mul_add, Matrix.add_mul]
    let L := sumInlMatrix (Σ k : Branch, d_out k) d_res
    let R := sumInrMatrix (Σ k : Branch, d_out k) d_res
    have hLR : Lᴴ * R = 0 := sumInlMatrix_orth_inr _ _
    have hLL : Lᴴ * L = 1 := sumInlMatrix_isometry _ _
    have hkillR : Lᴴ * (R * (effectMeasurePrepareCP hRes hρ₀).apply A * Rᴴ) * L = 0 := by
      calc Lᴴ * (R * (effectMeasurePrepareCP hRes hρ₀).apply A * Rᴴ) * L
          = (Lᴴ * R) * (effectMeasurePrepareCP hRes hρ₀).apply A * Rᴴ * L := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hLR, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    have hkeepL : ∀ M, Lᴴ * (L * M * Lᴴ) * L = M := fun M => by
      calc Lᴴ * (L * M * Lᴴ) * L
          = (Lᴴ * L) * M * (Lᴴ * L) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hLL, Matrix.one_mul, Matrix.mul_one]
    change (blockEmbedMatrix d_out k₀)ᴴ *
      (Lᴴ * (L * (KrausCPMap.sum fun k => (blockEmbedCP d_out k).comp (Φ k)).apply A * Lᴴ) * L +
        Lᴴ * (R * (effectMeasurePrepareCP hRes hρ₀).apply A * Rᴴ) * L) *
      blockEmbedMatrix d_out k₀ = (Φ k₀).apply A
    rw [hkillR, add_zero, hkeepL, KrausCPMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_eq_single k₀]
    · rw [KrausCPMap.comp_apply, hBlock_apply]
      calc (blockEmbedMatrix d_out k₀)ᴴ *
            (blockEmbedMatrix d_out k₀ * (Φ k₀).apply A * (blockEmbedMatrix d_out k₀)ᴴ) *
            blockEmbedMatrix d_out k₀
          = ((blockEmbedMatrix d_out k₀)ᴴ * blockEmbedMatrix d_out k₀) * (Φ k₀).apply A *
              ((blockEmbedMatrix d_out k₀)ᴴ * blockEmbedMatrix d_out k₀) := by
              simp only [Matrix.mul_assoc]
        _ = (Φ k₀).apply A := by
              rw [blockEmbedMatrix_conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
    · intro k _ hk
      rw [KrausCPMap.comp_apply, hBlock_apply]
      have hne : k₀ ≠ k := Ne.symm hk
      calc (blockEmbedMatrix d_out k₀)ᴴ *
            (blockEmbedMatrix d_out k * (Φ k).apply A * (blockEmbedMatrix d_out k)ᴴ) *
            blockEmbedMatrix d_out k₀
          = ((blockEmbedMatrix d_out k₀)ᴴ * blockEmbedMatrix d_out k) * (Φ k).apply A *
              (blockEmbedMatrix d_out k)ᴴ * blockEmbedMatrix d_out k₀ := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hBlock_orth hne, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  · intro A
    dsimp [Ψ, completedInstrumentCPTP]
    rw [KrausCPMap.add_apply, KrausCPMap.comp_apply, KrausCPMap.comp_apply,
      hInl_apply, hInr_apply, Matrix.mul_add, Matrix.add_mul]
    let L := sumInlMatrix (Σ k : Branch, d_out k) d_res
    let R := sumInrMatrix (Σ k : Branch, d_out k) d_res
    have hRL : Rᴴ * L = 0 := by
      have h := congr_arg conjTranspose (sumInlMatrix_orth_inr (Σ k : Branch, d_out k) d_res)
      simpa [L, R, conjTranspose_mul, conjTranspose_conjTranspose] using h
    have hRR : Rᴴ * R = 1 := sumInrMatrix_isometry _ _
    have hkillL : ∀ M : Matrix (Σ k : Branch, d_out k) (Σ k : Branch, d_out k) ℂ,
        Rᴴ * (L * M * Lᴴ) * R = 0 := fun M => by
      calc Rᴴ * (L * M * Lᴴ) * R = (Rᴴ * L) * M * Lᴴ * R := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hRL, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    have hkeepR : ∀ C : Matrix d_res d_res ℂ, Rᴴ * (R * C * Rᴴ) * R = C := fun C => by
      calc Rᴴ * (R * C * Rᴴ) * R = (Rᴴ * R) * C * (Rᴴ * R) := by simp only [Matrix.mul_assoc]
        _ = C := by rw [hRR, Matrix.one_mul, Matrix.mul_one]
    change Rᴴ * (L * (KrausCPMap.sum fun k => (blockEmbedCP d_out k).comp (Φ k)).apply A * Lᴴ) * R +
      Rᴴ * (R * (effectMeasurePrepareCP hRes hρ₀).apply A * Rᴴ) * R = _
    rw [hkillL, zero_add, hkeepR, effectMeasurePrepareCP_apply]

end SchurWeylBlock.FullSourceEquivariantCP

end
