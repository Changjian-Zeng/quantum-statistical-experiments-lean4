import BlockDiagMemory.Basic
import BlockDiagMemory.JointExponentSpectral
import BlockDiagMemory.BlockDiagCoveringRate
import BlockDiagMemory.SelfConversionDimHierarchy
import BlockDiagMemory.ChoiPositiveFloor
import BlockDiagMemory.TwoPlusOneUpperBound
import BlockDiagMemory.CoherentThreeDimSeparation

/-!
# Master Export: Direct-Sum Quantum Memory Covering Rate, Three-Tier Dimension Hierarchy, and Coherent Three-Dimensional Separation

This master module consolidates and exports the top-level theorems across all three pillars
of the formalization in `namespace BlockDiagMemory.Master`:

1. **Pillar I — Direct-Sum Quantum Memory Channels and Bipartite Edge-Covering Rate**
   (`JointExponentSpectral`, `BlockDiagCoveringRate`):
   * Spectral lower bound relating the finite-blocklength joint error-exponent tradeoff functional
     `finiteJointExponent` to the asymptotic Legendre-type envelope `experimentEnvelope`;
   * Same-block disjoint-support exclusion and dimension-sum / edge-cardinality bounds
     (`|I_ℓ| + |J_ℓ| ≤ d_ℓ` and `∑_ℓ |I_ℓ| |J_ℓ| ≤ ∑_ℓ ⌊d_ℓ^2 / 4⌋`);
   * Finitary necessity spectral transfer inequality for exact conversion through
     `⨁_{ℓ=1}^K M_{d_ℓ}(ℂ)`, bounded-box truncation equivalence, `λ`-contraction strict
     positive margin theorem, and single-qubit pure-endpoint collapse criterion.

2. **Pillar II — Self-Conversion Three-Tier Quantum Dimension and Message-Complexity Hierarchy**
   (`SelfConversionDimHierarchy`):
   * Gradient-image `ℓ_1`-covering forcing lemma and `ℓ_1`-net strict-margin sufficiency lemma;
   * Complete matching lower and upper bounds on block count `K_d(1 - ε)` and single-block
     quantum memory dimension `D(1 - ε)` across tiers `s = 2`, `s = 1`, and `s = 0`;
   * Explicit finite-dimensional density-matrix experiment realizations witnessing all three tiers.

3. **Pillar III — Choi Positive-Floor Zero-Error Channel Correction and Strict Coherent vs.
   Direct-Sum Three-Dimensional Quantum Memory Separation**
   (`ChoiPositiveFloor`, `TwoPlusOneUpperBound`, `CoherentThreeDimSeparation`):
   * Bidirectional Choi-Jamiolkowski `CPTPMap` characterization and universal zero-error two-state
     Hermitian linear perturbation theorem under a uniform Choi positive floor;
   * Petz Rényi moment data-processing inequality (`t ∈ (0, 1)`) and strict rate upper bound
     `< 41 / 50 = 0.82` for exact conversion of the faithful three-dimensional experiment pair
     `(sepSourceX, sepTargetY)` through `M_2(ℂ) ⊕ M_1(ℂ)` direct-sum quantum memory;
   * Exact zero-error `n → n` isometric encoding and Uhlmann-aligned positive-floor corrected
     decoding through coherent `M_3(ℂ)` quantum memory (`Q_3 ≥ 1`), establishing the strict
     dimensional separation `Q_3 ≥ 1 > 41 / 50 > S_{2 ⊕ 1}` on the same faithful pair.
-/

noncomputable section

namespace BlockDiagMemory.Master

open Matrix BigOperators ComplexConjugate
open scoped MatrixOrder ComplexOrder Kronecker

/-! ## Pillar I: Direct-Sum Quantum Memory and Bipartite Edge-Covering Rate -/

/-- Finite-blocklength joint error-exponent functional is lower bounded by the asymptotic
spectral Legendre envelope at every blocklength `m ≥ 1`. -/
theorem pillar1_joint_exponent_spectral_lower_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {Y : BinaryExperiment idx} (hY : Y.NonOrthogonal)
    {m : ℕ} (hm : 1 ≤ m) (x y : ℝ) :
    experimentEnvelope Y x y ≤ finiteJointExponent Y m x y :=
  BlockDiagMemory.finiteJointExponent_ge_experimentEnvelope hY hm x y

/-- Disjoint output supports of a direct-sum quantum memory channel force disjoint encoded supports
inside every individual matrix block `M_{d_ℓ}(ℂ)`. -/
theorem pillar1_same_block_disjoint_support {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {K : ℕ} {d : Fin K → ℕ}
    (Φ : BlockDiagChannel idx₁ idx₂ K d)
    {A B : Matrix idx₁ idx₁ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hdisj : LinearMap.range (Φ.apply A).mulVecLin ⊓
      LinearMap.range (Φ.apply B).mulVecLin = ⊥)
    (ℓ : Fin K) :
    LinearMap.range ((Φ.enc ℓ).apply A).mulVecLin ⊓
      LinearMap.range ((Φ.enc ℓ).apply B).mulVecLin = ⊥ :=
  BlockDiagMemory.same_block_disjoint_support Φ hA hB hdisj ℓ

/-- Same-block positive-eigenspace cardinality sum bound `|I_ℓ| + |J_ℓ| ≤ d_ℓ` and intra-block /
total active bipartite edge count bounds `∑_ℓ |I_ℓ| |J_ℓ| ≤ ∑_ℓ d_ℓ^2 / 4`. -/
theorem pillar1_same_block_dimension_and_edge_bounds {idx₁ idx₂ : Type*}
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
      ∑ ℓ : Fin K, (d ℓ) ^ 2 / 4) :=
  BlockDiagMemory.same_block_posEigen_bounds Φ hA hB hdisj

/-- Finitary bipartite edge-covering necessity inequality for exact `n → m` conversion of binary
quantum experiments through a direct-sum quantum memory `⨁_{ℓ=1}^K M_{d_ℓ}(ℂ)`. -/
theorem pillar1_bipartite_covering_necessity {idxX idxY : Type*}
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
          4 * Real.log (totalBlockDim d) / (n : ℝ) :=
  BlockDiagMemory.necessity_spectral_transfer hX_non hY_disj hY_non hn hm Φ hΦ0 hΦ1

/-- Equivalence between global first-quadrant bipartite edge covering and covering restricted to
the compact spectral box `[0, a_min(X)] × [0, b_min(X)]`. -/
theorem pillar1_bounded_box_truncation_iff {idx : Type*} [Fintype idx] [DecidableEq idx]
    {ι : Type*} {X : BinaryExperiment idx} (hX : X.NonOrthogonal)
    (uY : ℝ → ℝ → ℝ) (E : Finset ι) (hE : E.Nonempty)
    (a b : ι → ℝ) (r : ℝ) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      experimentEnvelope X x y ≥
        E.inf' hE (fun e => edgePenaltyKernel uY (a e) (b e) r x y)) ↔
    (∀ x ∈ Set.Icc (0 : ℝ) (minPosNegLog X.state0 X.h0.1),
     ∀ y ∈ Set.Icc (0 : ℝ) (minPosNegLog X.state1 X.h1.1),
      experimentEnvelope X x y ≥
        E.inf' hE (fun e => edgePenaltyKernel uY (a e) (b e) r x y)) :=
  BlockDiagMemory.covering_iff_bounded_box hX uY E hE a b r

/-- Uniform `λ`-contraction (`λ ∈ (0, 1)`) of any valid bipartite edge covering creates a strict
uniform positive spectral margin `(1 - λ) g_X(0, 0) > 0`. -/
theorem pillar1_lambda_contraction_strict_margin {idx : Type*} [Fintype idx] [DecidableEq idx]
    {ι : Type*} {X : BinaryExperiment idx}
    (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal)
    (uY : ℝ → ℝ → ℝ) (E : Finset ι) (hE : E.Nonempty)
    (a b : ι → ℝ) {r lam : ℝ} (hr : 0 < r) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hcov : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      experimentEnvelope X x y ≥
        E.inf' hE (fun e => edgePenaltyKernel uY (a e) (b e) r x y)) :
    0 < (1 - lam) * experimentSpectralFn X (0, 0) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      experimentEnvelope X x y ≥
        E.inf' hE (fun e =>
          edgePenaltyKernel uY (lam * a e) (lam * b e) (lam * r) x y) +
        (1 - lam) * experimentSpectralFn X (0, 0) :=
  BlockDiagMemory.lambda_scaling_strict_margin hX_disj hX_non uY E hE a b hr hlam hcov

/-- Single-qubit memory (`K = 1, d = 2`) pure-endpoint collapse criterion: bipartite edge covering
reduces to the single-ratio inequality `r ≤ g_X(0, 0) / g_Y(1, 1)`. -/
theorem pillar1_single_qubit_pure_endpoint_iff {idxX idxY : Type*}
    [Fintype idxX] [DecidableEq idxX] [Fintype idxY] [DecidableEq idxY]
    {X : BinaryExperiment idxX} {Y : BinaryExperiment idxY}
    (hX_non : X.NonOrthogonal) (hY_disj : Y.DisjointSupport) (hY_non : Y.NonOrthogonal)
    (I J : Finset (Fin 2)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hcard : I.card + J.card ≤ 2)
    (a b : Fin 2 → ℝ)
    (ha_min : I.inf' hI a = 0) (hb_min : J.inf' hJ b = 0)
    {r : ℝ} (hr : 0 < r) :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      experimentEnvelope X x y ≥
        (I ×ˢ J).inf' (hI.product hJ)
          (fun e => edgePenaltyKernel (experimentEnvelope Y) (a e.1) (b e.2) r x y)) ↔
    r ≤ experimentSpectralFn X (0, 0) / experimentSpectralFn Y (1, 1) :=
  BlockDiagMemory.single_qubit_pure_endpoint_iff
    hX_non hY_disj hY_non I J hI hJ hcard a b ha_min hb_min hr

/-! ## Pillar II: Self-Conversion Three-Tier Quantum Dimension and Message-Complexity Hierarchy -/

/-- Gradient-image `ℓ_1`-covering forcing lemma: any valid self-covering edge configuration at rate
`1 - ε` must cover the interior gradient image `grad(W₀)` within `ℓ_1`-radius `(M_g / δ) ε`. -/
theorem pillar2_gradient_image_l1_covering_forced {ι : Type*}
    {g : ℝ × ℝ → ℝ}
    (hg_bdd : ∃ M : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 → g w ≤ M)
    {W₀ : Set (ℝ × ℝ)} {grad : ℝ × ℝ → ℝ × ℝ} {δ M_g : ℝ}
    (hδ : 0 < δ)
    (hW₀_sub : ∀ w ∈ W₀, w.1 ∈ Set.Icc δ (1 - δ) ∧ w.2 ∈ Set.Icc δ (1 - δ))
    (hgrad_nn : ∀ w ∈ W₀, 0 ≤ (grad w).1 ∧ 0 ≤ (grad w).2)
    (hgrad_env : ∀ w ∈ W₀,
      jointExponentEnvelope g (grad w).1 (grad w).2 =
        g w - w.1 * (grad w).1 - w.2 * (grad w).2)
    (hg_le : ∀ w ∈ W₀, g w ≤ M_g)
    (E : Finset ι) (hE : E.Nonempty) (p : ι → ℝ × ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hcov : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      jointExponentEnvelope g x y ≥
        E.inf' hE (fun e =>
          edgePenaltyKernel (jointExponentEnvelope g) (p e).1 (p e).2 (1 - ε) x y)) :
    ∀ w ∈ W₀, ∃ e ∈ E, l1Dist2 (p e) (grad w) ≤ (M_g / δ) * ε :=
  BlockDiagMemory.gradient_image_l1_covering_forced
    hg_bdd hδ hW₀_sub hgrad_nn hgrad_env hg_le E hE p hε hcov

/-- Sufficiency of an `ℓ_1`-net of radius `ε g_X(0, 0) / 4` on an envelope-generating set for
strict-margin self-covering at rate `1 - ε`. -/
theorem pillar2_l1_net_strict_self_cover {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal)
    {Z_set : Set (ℝ × ℝ)}
    (hgen : GeneratesEnvelopeOnBox (experimentEnvelope X)
      (minPosNegLog X.state0 X.h0.1) (minPosNegLog X.state1 X.h1.1) Z_set)
    {K d : ℕ} (cfg : UniformBlockCoveringConfig K d)
    (hE : cfg.edges.Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hnet : ∀ z ∈ Z_set, ∃ e ∈ cfg.edges,
      l1Dist2 (cfg.edgePoint e) z ≤ ε * experimentSpectralFn X (0, 0) / 4) :
    cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
      (ε * experimentSpectralFn X (0, 0) / 2) :=
  BlockDiagMemory.l1_net_strict_self_cover hX_disj hX_non hgen cfg hE hε hnet

/-- Tier `s = 2` lower bound: when the interior gradient image contains a 2D square of side `η > 0`,
self-conversion at rate `1 - ε` requires `|E| ≥ c₂ / ε^2`, `K ≥ 4 c₂ / (d^2 ε^2)`, and single-block
dimension `d ≥ 2 √c₂ / ε`. -/
theorem pillar2_tier2_lower_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_non : X.NonOrthogonal)
    {W₀ : Set (ℝ × ℝ)} {grad : ℝ × ℝ → ℝ × ℝ} {δ M_g x₀ y₀ η : ℝ}
    (hδ : 0 < δ) (hMg : 0 < M_g) (hη : 0 < η)
    (hW₀_sub : ∀ w ∈ W₀, w.1 ∈ Set.Icc δ (1 - δ) ∧ w.2 ∈ Set.Icc δ (1 - δ))
    (hgrad_nn : ∀ w ∈ W₀, 0 ≤ (grad w).1 ∧ 0 ≤ (grad w).2)
    (hgrad_env : ∀ w ∈ W₀,
      experimentEnvelope X (grad w).1 (grad w).2 =
        experimentSpectralFn X w - w.1 * (grad w).1 - w.2 * (grad w).2)
    (hg_le : ∀ w ∈ W₀, experimentSpectralFn X w ≤ M_g)
    (hbox_sub : Set.Icc x₀ (x₀ + η) ×ˢ Set.Icc y₀ (y₀ + η) ⊆ grad '' W₀) :
    let c₂ := min (1 : ℝ) ((η * δ / (6 * M_g)) ^ 2)
    0 < c₂ ∧
    ∀ {K d : ℕ} (_hd : 1 ≤ d) {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1)
      (cfg : UniformBlockCoveringConfig K d),
      cfg.ValidSelfCover (experimentEnvelope X) (1 - ε) →
      (cfg.edges.card : ℝ) ≥ c₂ / ε ^ 2 ∧
      (K : ℝ) ≥ 4 * c₂ / ((d : ℝ) ^ 2 * ε ^ 2) ∧
      (K = 1 → (d : ℝ) ≥ 2 * Real.sqrt c₂ / ε) :=
  BlockDiagMemory.s2_box_covering_lower_bound
    hX_non hδ hMg hη hW₀_sub hgrad_nn hgrad_env hg_le hbox_sub

/-- Tier `s = 2` universal grid-packing upper bound achieving `K ≤ C₂ max(1, (d ε)^{-2})` and
single-block dimension `D ≤ C₂' / ε` with strict positive spectral margin. -/
theorem pillar2_tier2_upper_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal) :
    ∃ (C₂ C₂' : ℝ), 0 < C₂ ∧ 0 < C₂' ∧
      (∀ {d : ℕ} (_hd : 2 ≤ d) {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1),
        ∃ (K : ℕ) (cfg : UniformBlockCoveringConfig K d),
          1 ≤ K ∧
          (K : ℝ) ≤ C₂ * max 1 (((d : ℝ) * ε)⁻¹ ^ 2) ∧
          cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
            (ε * experimentSpectralFn X (0, 0) / 2)) ∧
      (∀ {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1),
        ∃ (D : ℕ) (cfg : UniformBlockCoveringConfig 1 D),
          2 ≤ D ∧
          (D : ℝ) ≤ C₂' / ε ∧
          cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
            (ε * experimentSpectralFn X (0, 0) / 2)) :=
  BlockDiagMemory.s2_grid_packing_upper_bound hX_disj hX_non

/-- Tier `s = 1` lower bound: when a coordinate projection of the interior gradient image covers a
non-degenerate interval `[t₀, t₀ + η]`, self-conversion at rate `1 - ε` requires `K d ≥ c₁ / ε`,
`K ≥ c₁ / (d ε)`, and single-block dimension `d ≥ c₁ / ε`. -/
theorem pillar2_tier1_lower_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_non : X.NonOrthogonal)
    {W₀ : Set (ℝ × ℝ)} {grad : ℝ × ℝ → ℝ × ℝ} {δ M_g t₀ η : ℝ}
    (hδ : 0 < δ) (hMg : 0 < M_g) (hη : 0 < η)
    (hW₀_sub : ∀ w ∈ W₀, w.1 ∈ Set.Icc δ (1 - δ) ∧ w.2 ∈ Set.Icc δ (1 - δ))
    (hgrad_nn : ∀ w ∈ W₀, 0 ≤ (grad w).1 ∧ 0 ≤ (grad w).2)
    (hgrad_env : ∀ w ∈ W₀,
      experimentEnvelope X (grad w).1 (grad w).2 =
        experimentSpectralFn X w - w.1 * (grad w).1 - w.2 * (grad w).2)
    (hg_le : ∀ w ∈ W₀, experimentSpectralFn X w ≤ M_g)
    (hproj_cov : (∀ t ∈ Set.Icc t₀ (t₀ + η), ∃ w ∈ W₀, (grad w).1 = t) ∨
                 (∀ t ∈ Set.Icc t₀ (t₀ + η), ∃ w ∈ W₀, (grad w).2 = t)) :
    let c₁ := min (1 : ℝ) (η * δ / (6 * M_g))
    0 < c₁ ∧
    ∀ {K d : ℕ} (_hd : 1 ≤ d) {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1)
      (cfg : UniformBlockCoveringConfig K d),
      cfg.ValidSelfCover (experimentEnvelope X) (1 - ε) →
      ((K * d : ℕ) : ℝ) ≥ c₁ / ε ∧
      (K : ℝ) ≥ c₁ / ((d : ℝ) * ε) ∧
      (K = 1 → (d : ℝ) ≥ c₁ / ε) :=
  BlockDiagMemory.s1_interval_projection_lower_bound
    hX_non hδ hMg hη hW₀_sub hgrad_nn hgrad_env hg_le hproj_cov

/-- Tier `s = 1` monotone-arc packing upper bound achieving `K ≤ C₁ max(1, (d ε)^{-1})` and
single-block dimension `D ≤ C₁' / ε` with strict positive spectral margin. -/
theorem pillar2_tier1_upper_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal)
    {M : ℕ} (hM : 1 ≤ M) (arcs : Fin M → PlanarMonotoneArc)
    {V : ℝ} (hV_nn : 0 ≤ V) (hV_ub : ∀ a : Fin M, (arcs a).variation ≤ V)
    (hgen : GeneratesEnvelopeOnBox (experimentEnvelope X)
      (minPosNegLog X.state0 X.h0.1) (minPosNegLog X.state1 X.h1.1)
      (⋃ a : Fin M, (arcs a).arc '' Set.Icc (0 : ℝ) 1)) :
    ∃ (C₁ C₁' : ℝ), 0 < C₁ ∧ 0 < C₁' ∧
      (∀ {d : ℕ} (_hd : 2 ≤ d) {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1),
        ∃ (K : ℕ) (cfg : UniformBlockCoveringConfig K d),
          1 ≤ K ∧
          (K : ℝ) ≤ C₁ * max 1 (((d : ℝ) * ε)⁻¹) ∧
          cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
            (ε * experimentSpectralFn X (0, 0) / 2)) ∧
      (∀ {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1),
        ∃ (D : ℕ) (cfg : UniformBlockCoveringConfig 1 D),
          2 ≤ D ∧
          (D : ℝ) ≤ C₁' / ε ∧
          cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
            (ε * experimentSpectralFn X (0, 0) / 2)) :=
  BlockDiagMemory.s1_monotone_arc_packing_upper_bound hX_disj hX_non hM arcs hV_nn hV_ub hgen

/-- Tier `s = 0` singleton-generator constant complexity: a single quantum block of any dimension
`d ≥ 2` with a single active edge achieves strict-margin self-covering for all `ε ∈ (0, 1)`. -/
theorem pillar2_tier0_constant_complexity {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X : BinaryExperiment idx} (hX_disj : X.DisjointSupport) (hX_non : X.NonOrthogonal)
    {z₀ : ℝ × ℝ} (hz₀_nn : 0 ≤ z₀.1 ∧ 0 ≤ z₀.2)
    (hgen : GeneratesEnvelopeOnBox (experimentEnvelope X)
      (minPosNegLog X.state0 X.h0.1) (minPosNegLog X.state1 X.h1.1) {z₀})
    {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ cfg : UniformBlockCoveringConfig 1 d,
      cfg.edges.card = 1 ∧
      cfg.StrictSelfCover (experimentEnvelope X) (1 - ε)
        (ε * experimentSpectralFn X (0, 0) / 2) :=
  BlockDiagMemory.s0_singleton_constant_complexity hX_disj hX_non hz₀_nn hgen hd hε

/-- Explicit density-matrix realization witnessing Tier `s = 0` (`tier0PureExperiment`). -/
theorem pillar2_tier0_matrix_realization :
    tier0PureExperiment.DisjointSupport ∧
    tier0PureExperiment.NonOrthogonal ∧
    (∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier0PureExperiment w = Real.log 2) ∧
    GeneratesEnvelopeOnBox (experimentEnvelope tier0PureExperiment)
      (minPosNegLog tier0PureExperiment.state0 tier0PureExperiment.h0.1)
      (minPosNegLog tier0PureExperiment.state1 tier0PureExperiment.h1.1)
      {(0, 0)} :=
  BlockDiagMemory.tier0PureExperiment_properties

/-- Explicit density-matrix realization witnessing Tier `s = 1` (`tier1PureMixedExperiment`). -/
theorem pillar2_tier1_matrix_realization :
    tier1PureMixedExperiment.DisjointSupport ∧
    tier1PureMixedExperiment.NonOrthogonal ∧
    (∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier1PureMixedExperiment w = tier1Spectral1D w.2) ∧
    0 < tier1Grad1D (1 / 4) - tier1Grad1D (3 / 4) ∧
    (∀ w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4),
      0 ≤ (0 : ℝ) ∧ 0 ≤ tier1Grad1D w.2 ∧
      experimentEnvelope tier1PureMixedExperiment 0 (tier1Grad1D w.2) =
        experimentSpectralFn tier1PureMixedExperiment w -
          w.1 * 0 - w.2 * tier1Grad1D w.2) ∧
    (∀ t ∈ Set.Icc (tier1Grad1D (3 / 4)) (tier1Grad1D (1 / 4)),
      ∃ w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4),
        tier1Grad1D w.2 = t) :=
  BlockDiagMemory.tier1PureMixedExperiment_properties

/-- Explicit density-matrix realization witnessing Tier `s = 2`
(`tier2SwappedProductExperiment`). -/
theorem pillar2_tier2_matrix_realization :
    tier2SwappedProductExperiment.DisjointSupport ∧
    tier2SwappedProductExperiment.NonOrthogonal ∧
    (∀ w : ℝ × ℝ, w.1 ∈ Set.Icc (0 : ℝ) 1 → w.2 ∈ Set.Icc (0 : ℝ) 1 →
      experimentSpectralFn tier2SwappedProductExperiment w =
        tier1Spectral1D w.1 + tier1Spectral1D w.2) ∧
    0 < tier1Grad1D (1 / 4) - tier1Grad1D (3 / 4) ∧
    (∀ w ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4),
      0 ≤ tier1Grad1D w.1 ∧ 0 ≤ tier1Grad1D w.2 ∧
      experimentEnvelope tier2SwappedProductExperiment (tier1Grad1D w.1) (tier1Grad1D w.2) =
        experimentSpectralFn tier2SwappedProductExperiment w -
          w.1 * tier1Grad1D w.1 - w.2 * tier1Grad1D w.2) ∧
    (Set.Icc (tier1Grad1D (3 / 4)) (tier1Grad1D (1 / 4)) ×ˢ
      Set.Icc (tier1Grad1D (3 / 4)) (tier1Grad1D (1 / 4)) ⊆
      (fun w : ℝ × ℝ => (tier1Grad1D w.1, tier1Grad1D w.2)) ''
        (Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4))) :=
  BlockDiagMemory.tier2SwappedProductExperiment_properties

/-! ## Pillar III: Choi Positive-Floor Zero-Error Correction and Coherent Three-Dimensional Separation -/

/-- Bidirectional Choi-Jamiolkowski characterization of finite-Kraus `CPTPMap` quantum channels. -/
theorem pillar3_choi_jamiolkowski_iff {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂]
    (Λ : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ) :
    ((choiMatrix Λ).PosSemidef ∧ partialTraceOut (choiMatrix Λ) = 1) ↔
      ∃ Φ : CPTPMap idx₁ idx₂, ∀ H : Matrix idx₁ idx₁ ℂ, Φ.apply H = Λ H :=
  BlockDiagMemory.choi_cptp_iff Λ

/-- Universal zero-error two-state linear Hermitian perturbation theorem for quantum channels
admitting a uniform Choi positive floor `c₀ I`. -/
theorem pillar3_choi_positive_floor_two_state_correction {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (Λ : CPTPMap idx₁ idx₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfloor : LoewnerLE ((c₀ : ℂ) • (1 : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ))
      (choiMatrix Λ.apply))
    {ρ₀ ρ₁ : Matrix idx₁ idx₁ ℂ}
    {C_tar D_tar : Matrix idx₂ idx₂ ℂ}
    {L₀ L₁ : Matrix idx₁ idx₁ ℂ}
    (hL₀_herm : L₀.IsHermitian) (hL₁_herm : L₁.IsHermitian)
    (hL00 : (L₀ * ρ₀).trace = 1) (hL01 : (L₀ * ρ₁).trace = 0)
    (hL10 : (L₁ * ρ₀).trace = 0) (hL11 : (L₁ * ρ₁).trace = 1)
    (hΔ₀_herm : (C_tar - Λ.apply ρ₀).IsHermitian)
    (hΔ₁_herm : (D_tar - Λ.apply ρ₁).IsHermitian)
    (hΔ₀_tr : (C_tar - Λ.apply ρ₀).trace = 0)
    (hΔ₁_tr : (D_tar - Λ.apply ρ₁).trace = 0)
    (hquad : ∀ v : idx₁ × idx₂ → ℂ,
      |(star v ⬝ᵥ (choiMatrix
          (twoStateCorrectionLinearMap L₀ L₁ (C_tar - Λ.apply ρ₀) (D_tar - Λ.apply ρ₁)) *ᵥ v)).re| ≤
        c₀ * (star v ⬝ᵥ v).re) :
    ∃ Λ_tilde : CPTPMap idx₁ idx₂,
      (∀ H : Matrix idx₁ idx₁ ℂ,
        Λ_tilde.apply H = Λ.apply H + (L₀ * H).trace • (C_tar - Λ.apply ρ₀) +
          (L₁ * H).trace • (D_tar - Λ.apply ρ₁)) ∧
      Λ_tilde.apply ρ₀ = C_tar ∧
      Λ_tilde.apply ρ₁ = D_tar :=
  BlockDiagMemory.choi_positive_floor_two_state_correction
    Λ hc₀ hfloor hL₀_herm hL₁_herm hL00 hL01 hL10 hL11
    hΔ₀_herm hΔ₁_herm hΔ₀_tr hΔ₁_tr hquad

/-- Positive-semidefinite difference domination corollary for zero-error two-state Choi
positive-floor channel correction. -/
theorem pillar3_choi_positive_floor_psd_diff_correction {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (Λ : CPTPMap idx₁ idx₂)
    {c₀ c_L : ℝ} (hc₀ : 0 < c₀) (hc_L : 0 ≤ c_L)
    (hfloor : LoewnerLE ((c₀ : ℂ) • (1 : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ))
      (choiMatrix Λ.apply))
    {ρ₀ ρ₁ : Matrix idx₁ idx₁ ℂ}
    {C_tar D_tar : Matrix idx₂ idx₂ ℂ}
    {L₀ L₁ : Matrix idx₁ idx₁ ℂ}
    (hL₀_herm : L₀.IsHermitian) (hL₁_herm : L₁.IsHermitian)
    (hL₀_lo : LoewnerLE (-(c_L : ℂ) • 1) L₀) (hL₀_hi : LoewnerLE L₀ ((c_L : ℂ) • 1))
    (hL₁_lo : LoewnerLE (-(c_L : ℂ) • 1) L₁) (hL₁_hi : LoewnerLE L₁ ((c_L : ℂ) • 1))
    (hL00 : (L₀ * ρ₀).trace = 1) (hL01 : (L₀ * ρ₁).trace = 0)
    (hL10 : (L₁ * ρ₀).trace = 0) (hL11 : (L₁ * ρ₁).trace = 1)
    {P₀_pos P₀_neg P₁_pos P₁_neg : Matrix idx₂ idx₂ ℂ}
    (hP₀_pos : P₀_pos.PosSemidef) (hP₀_neg : P₀_neg.PosSemidef)
    (hP₁_pos : P₁_pos.PosSemidef) (hP₁_neg : P₁_neg.PosSemidef)
    (hΔ₀_eq : C_tar - Λ.apply ρ₀ = P₀_pos - P₀_neg)
    (hΔ₁_eq : D_tar - Λ.apply ρ₁ = P₁_pos - P₁_neg)
    (hP₀_tr : P₀_pos.trace = P₀_neg.trace)
    (hP₁_tr : P₁_pos.trace = P₁_neg.trace)
    (hdom : c_L * (P₀_pos.trace.re + P₀_neg.trace.re +
        P₁_pos.trace.re + P₁_neg.trace.re) ≤ c₀) :
    ∃ Λ_tilde : CPTPMap idx₁ idx₂,
      (∀ H : Matrix idx₁ idx₁ ℂ,
        Λ_tilde.apply H = Λ.apply H + (L₀ * H).trace • (C_tar - Λ.apply ρ₀) +
          (L₁ * H).trace • (D_tar - Λ.apply ρ₁)) ∧
      Λ_tilde.apply ρ₀ = C_tar ∧
      Λ_tilde.apply ρ₁ = D_tar :=
  BlockDiagMemory.choi_positive_floor_two_state_correction_of_psd_diff
    Λ hc₀ hc_L hfloor hL₀_herm hL₁_herm hL₀_lo hL₀_hi hL₁_lo hL₁_hi
    hL00 hL01 hL10 hL11 hP₀_pos hP₀_neg hP₁_pos hP₁_neg hΔ₀_eq hΔ₁_eq hP₀_tr hP₁_tr hdom

/-- Data-processing monotonicity of the Petz Rényi overlap moment `Tr(A^t B^{1 - t})` for `t ∈ (0, 1)`
under arbitrary `CPTPMap` quantum channels. -/
theorem pillar3_petz_data_processing_inequality {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (Φ : CPTPMap idx₁ idx₂)
    {A B : Matrix idx₁ idx₁ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    petzMoment A B t ≤ petzMoment (Φ.apply A) (Φ.apply B) t :=
  BlockDiagMemory.petzMoment_le_cptp Φ hA hB ht

/-- Finitary conversion-rate upper bound for exact conversion of `(sepSourceX, sepTargetY)` through
`M_2(ℂ) ⊕ M_1(ℂ)` direct-sum quantum memory at all blocklengths `n ≥ 1`. -/
theorem pillar3_two_plus_one_finitary_rate_ub {n m : ℕ} (hn : 1 ≤ n)
    (Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1])
    (h0 : Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
      tensorPowerMat sepTargetY.state0 m)
    (h1 : Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
      tensorPowerMat sepTargetY.state1 m) :
    (m : ℝ) / (n : ℝ) ≤
      (1.27 + 1.75 * 0.415 / 0.99) / 2.46 + 0.03 / (2.46 * (n : ℝ)) :=
  BlockDiagMemory.two_plus_one_finitary_rate_ub hn Ch h0 h1

/-- Strict finitary rate bound `m / n < 41 / 50 = 0.82` for exact conversion of
`(sepSourceX, sepTargetY)` through `M_2(ℂ) ⊕ M_1(ℂ)` direct-sum quantum memory for all `n ≥ 3`. -/
theorem pillar3_two_plus_one_finitary_rate_lt_82 {n m : ℕ} (hn : 3 ≤ n)
    (Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1])
    (h0 : Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
      tensorPowerMat sepTargetY.state0 m)
    (h1 : Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
      tensorPowerMat sepTargetY.state1 m) :
    (m : ℝ) / (n : ℝ) < 41 / 50 :=
  BlockDiagMemory.two_plus_one_finitary_rate_lt_82 hn Ch h0 h1

/-- Asymptotic achievable rate upper bound `r ≤ (1.27 + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50` for
exact conversion of `(sepSourceX, sepTargetY)` through `M_2(ℂ) ⊕ M_1(ℂ)` direct-sum memory. -/
theorem pillar3_two_plus_one_asymptotic_rate_lt {r : ℝ}
    (h_ach : ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
      r ≤ (m : ℝ) / (n : ℝ) ∧
      ∃ Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1],
        Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 m ∧
        Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 m) :
    r ≤ ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 ∧
    ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50 :=
  BlockDiagMemory.two_plus_one_asymptotic_rate_lt h_ach

/-- Exact zero-error `n → n` conversion of `(sepSourceX, sepTargetY)` through a single coherent
three-dimensional quantum memory `Matrix (Fin 3) (Fin 3) ℂ` for every blocklength `n ≥ 1`. -/
theorem pillar3_coherent_three_dim_exact_conversion_from_one {n : ℕ} (hn : 1 ≤ n) :
    ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3))
      (𝒟 : CPTPMap (Fin 3) (Fin n → Fin 3)),
      (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state0 n) =
        tensorPowerMat sepTargetY.state0 n ∧
      (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state1 n) =
        tensorPowerMat sepTargetY.state1 n :=
  BlockDiagMemory.coherent_three_dim_exact_conversion_from_one hn

/-- Asymptotic threshold formulation of exact zero-error `n → n` conversion of
`(sepSourceX, sepTargetY)` through coherent three-dimensional quantum memory `M_3(ℂ)`. -/
theorem pillar3_coherent_three_dim_exact_conversion :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3))
        (𝒟 : CPTPMap (Fin 3) (Fin n → Fin 3)),
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 n ∧
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 n :=
  BlockDiagMemory.coherent_three_dim_exact_conversion

/-- Coherent three-dimensional quantum memory achieves exact asymptotic conversion rate `Q_3 ≥ 1`
on `(sepSourceX, sepTargetY)`. -/
theorem pillar3_coherent_three_dim_rate_ge_one :
    ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
      (1 : ℝ) ≤ (m : ℝ) / (n : ℝ) ∧
      ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3))
        (𝒟 : CPTPMap (Fin 3) (Fin m → Fin 3)),
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 m ∧
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 m :=
  BlockDiagMemory.coherent_three_dim_rate_ge_one

/-- Main Separation Theorem: on the same faithful full-rank three-dimensional quantum experiment
pair `(sepSourceX, sepTargetY)`, coherent `M_3(ℂ)` quantum memory achieves exact zero-error `n → n`
conversion (rate `≥ 1`), whereas every exact zero-error conversion through `M_2(ℂ) ⊕ M_1(ℂ)`
direct-sum quantum memory has rate strictly below `41 / 50 = 0.82`. -/
theorem pillar3_coherent_vs_block_diag_three_dim_separation :
    (IsFaithfulState sepSourceX.state0 ∧
     IsFaithfulState sepSourceX.state1 ∧
     IsFaithfulState sepTargetY.state0 ∧
     IsFaithfulState sepTargetY.state1) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (ℰ : CPTPMap (Fin n → Fin 3) (Fin 3))
        (𝒟 : CPTPMap (Fin 3) (Fin n → Fin 3)),
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 n ∧
        (𝒟.comp ℰ).apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 n) ∧
    (∀ {n m : ℕ}, 3 ≤ n →
      ∀ Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1],
        Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 m →
        Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 m →
        (m : ℝ) / (n : ℝ) < 41 / 50) ∧
    (∀ {r : ℝ},
      (∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
        r ≤ (m : ℝ) / (n : ℝ) ∧
        ∃ Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1],
          Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
            tensorPowerMat sepTargetY.state0 m ∧
          Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
            tensorPowerMat sepTargetY.state1 m) →
      r ≤ ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 ∧
      ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50 ∧
      (41 / 50 : ℝ) < 1) :=
  BlockDiagMemory.coherent_vs_block_diag_three_dim_separation

end BlockDiagMemory.Master

end
