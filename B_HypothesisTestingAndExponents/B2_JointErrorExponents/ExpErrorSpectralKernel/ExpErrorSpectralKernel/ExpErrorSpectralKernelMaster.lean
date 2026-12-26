module

public import ExpErrorSpectralKernel.Basic
public import ExpErrorSpectralKernel.DualPostProcessing
public import ExpErrorSpectralKernel.TwoDirectionSplicingAndHelly
public import ExpErrorSpectralKernel.SignedReconstructionDuality
public import ExpErrorSpectralKernel.GradedCharacterAndMinSplicing

/-!
# Exponential-Error Catalytic Splicing and Spectral-Kernel Signed Reconstruction — Master Theorems

This top-level module aggregates the complete, zero-compromise formalization of the two central
operator-algebraic and convex-analytic pillars connecting exponential-error catalytic experiment
synthesis with spectral-kernel signed reconstruction classification:

## Pillar I: Exponential-Error Unified Dual CPTP Post-Processing, Spectral Splicing & Convex Refutation
- `master_pillar_I_dual_cptp_postprocessing`:
  Explicit finite-Kraus physical channels `Φ_depol : CPTPMap d d` and `Φ_coin : CPTPMap 2 d`
  mapping the depolarized smoothed target `U_i = (1 - δ') P_i + δ' Ω` and the symmetric binary
  classical coin `C_i` row-wise **exactly** onto `T_i = (1 - δ) P_i + (1 - λ) δ P_{1 - i} + λ δ Ω`,
  together with faithfulness, prefactor-free effect-test variation `≤ δ`, exact half-trace-norm
  `(1/2) ‖T_i - P_i‖₁ ≤ δ`, dual CPTP data-processing divergence upper bounds, and the classical
  log-likelihood ratio bound `log((1 - w)/w) ≤ -log δ - log(1 - λ)`.
- `master_pillar_I_unified_full_rank_regime`:
  In the sharp interior exponent regime `0 < δ < 1 / (2 - λ)`, simultaneously establishes
  `δ' ∈ (0, 1)`, `w ∈ (0, 1/2)`, faithfulness of `T`, `U`, and `C`, and exact CPTP convertibility
  `U → T` and `C → T`.
- `master_pillar_I_half_order_two_term_escape`:
  Exact two-term symmetric binary reading factorization, uniform `(1 - λ)^{1/2}` lower bound across
  `s ∈ [1/2, 1)`, and the asymptotic half-order `-2 log 2` escape theorem for `δ_n = e^{-n β}`,
  `λ_n = 1 / (n + 1)` under `n (s_n - 1/2) → 0`.
- `master_pillar_I_two_direction_spectral_splicing`:
  Decohered spectral-truncation two-direction splicing of independent directional candidates into
  a common full-rank pair `(V_0, V_1)` with `(1/2) ‖V_0 - P_0‖₁ ≤ (1 + 2 D) δ_0`,
  `(1/2) ‖V_1 - P_1‖₁ ≤ 2 D δ_1`, pointwise and Loewner domination `(W_0)_H + B_L ≤ (2 D + 4) V_0`,
  and low-region mass bounds `∑_L B ≤ t_0`, `∑_L W_0 ≤ 3 t_0`.
- `master_pillar_I_convex_helly_linear_refutation` & `master_pillar_I_schur_dim_linear_refutation`:
  Necessary and sufficient `k ≤ m + 1` (resp. `k ≤ d_*` when `m = d_* - 1`) convex Helly +
  Hahn–Banach supporting affine refutation certificate `∀ A ∈ 𝒦, a(A) ≥ c > 0` with
  `a ≤ ∑_{l=1}^k w_l f_{φ_l}`.

## Pillar II: Spectral-Kernel Rank-At-Most-Two Hermitian Duality, Graded Rank-One Characters & Min-Ratio Splicing
- `master_pillar_II_rank_le_two_hermitian_witness`:
  Equivalence `R_U(M, N) = ‖M_U^{1/2} N_U^{1/2}‖_{op}`, unit-sphere attainment `⟨u, v⟩ = R_U(M, N)`,
  and explicit rank-at-most-two Hermitian witness `T = (1 / 2) (u vᴴ + v uᴴ)` satisfying
  `Tr T = R_U(M, N)` and `‖Tr(T Jᴴ J)‖ ≤ √(κ_a(J) κ_b(J)) R_V(M, N)` for all target spaces.
- `master_pillar_II_complex_signed_reconstruction` & `master_pillar_II_spectral_kernel_signed_reconstruction`:
  Complex-coefficient signed resolution inequality `r_U^h ≤ ∑_j ‖t_j‖ κ(J_j) r_{V_j}^h` from
  `∑_j t_j J_jᴴ J_j = I_U` (`t_j ∈ ℂ`), chained directly with the spectral-kernel Hermitian witness.
- `master_pillar_II_graded_rank_one_character_and_tensor_power`:
  Symmetric-square matrix-unit column-exchange identity `E_{i j} ⊙ E_{k l} = E_{i l} ⊙ E_{k j}`,
  rank-one character equivalence `C_{i j} C_{k l} = C_{i l} C_{k j} ↔ ∃ u v, ∀ K, χ(K) = ⟨u, K v⟩`,
  and inductive `m`-fold tensor product identity `∏_r χ(K_r) = ⟨u^{⊗ m}, (K_0 ⊗ ⋯ ⊗ K_{m-1}) v^{⊗ m}⟩`.
- `master_pillar_II_tensor_directSum_min_ratio_splicing` &
  `master_pillar_II_concrete_diag_spectral_kernel_min_splicing`:
  Exact minimum-ratio splicing identity `r(U) / r(V) = min_{j ∈ ι} (r(U_j) / r(V_j))` and
  simultaneous strict-comparison equivalence `(∀ j ∈ ι, r(U_j) / r(V_j) > 1) ↔ r(U) / r(V) > 1`,
  together with concrete realization on positive-definite diagonal spectral-kernel matrix pairs.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExpErrorSpectralKernel.Master

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate

/-! ## Pillar I Master Theorems -/

/-- **Master Theorem I.A (Dual Explicit Kraus Post-Processing, Prefactor-Free Variation & Monotone Bounds)**:
    Constructs genuine finite-Kraus channels `Φ_depol : CPTPMap d d` (for `0 < δ < 1 / (2(1 - λ))`)
    and `Φ_coin : CPTPMap 2 d` (for `0 < δ < 1`), proving exact row-wise conversion onto `T_i`,
    full-rank faithfulness of `T`, quantum effect-test variation `≤ δ`, Helstrom half-trace-norm
    `≤ δ`, dual CPTP data-processing upper bounds, and classical log-likelihood ratio bound. -/
theorem master_pillar_I_dual_cptp_postprocessing {d : ℕ}
    (P : Experiment 2 d) (hP : IsValidExperiment P)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : IsFaithfulState Ω)
    {δ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ0 : 0 < δ) (hδ_ub : δ < 1 / (2 * (1 - lam))) (hδ1 : δ < 1) :
    let T := unifiedApproxTarget P Ω δ lam
    let U := smoothedTarget P Ω δ lam
    let w := coinWeight δ lam
    let C := symmetricCoinExp w
    (∃ Φ_depol : CPTPMap d d, ∀ i : Fin 2, Φ_depol.apply (U i) = T i) ∧
    (∃ Φ_coin : CPTPMap 2 d, ∀ i : Fin 2, Φ_coin.apply (C i) = T i) ∧
    IsFaithfulExperiment T ∧
    (∀ (i : Fin 2) {E : Matrix (Fin d) (Fin d) ℂ},
      IsQuantumEffect E → ‖Matrix.trace (E * (T i - P i))‖ ≤ δ) ∧
    (∀ i : Fin 2,
      sSup {t : ℝ | ∃ E : Matrix (Fin d) (Fin d) ℂ,
        IsQuantumEffect E ∧ t = ‖Matrix.trace (E * (T i - P i))‖} ≤ δ) ∧
    (∀ i : Fin 2,
      halfTraceNorm
        ((unifiedApproxTarget_isValid hP hΩ.isDensityMatrix
          (le_of_lt hlam0) (le_of_lt hlam1) (le_of_lt hδ0) (le_of_lt hδ1) i).1.1.sub (hP i).1.1) ≤ δ) ∧
    (∀ (D_phi : ∀ {k : ℕ}, Experiment 2 k → ℝ),
      (∀ {k₁ k₂ : ℕ} {A : Experiment 2 k₁} {B : Experiment 2 k₂},
        ExactConvertible A B → D_phi B ≤ D_phi A) →
      D_phi T ≤ D_phi U ∧ D_phi T ≤ D_phi C) ∧
    Real.log ((1 - w) / w) ≤ -Real.log δ - Real.log (1 - lam) := by
  have hlamδ : lam * δ < 1 := by nlinarith
  refine ⟨exactConvertible_smoothedTarget_unifiedApproxTarget P hP Ω hΩ.2 δ lam hlam1 hδ0 hδ_ub,
    exactConvertible_symmetricCoin_unifiedApproxTarget P hP Ω hΩ.isDensityMatrix δ lam hlam0 hδ0 hlamδ,
    unifiedApproxTarget_isFaithful hP hΩ hlam0 hlam1 hδ0 (le_of_lt hδ1),
    fun i E hE => unifiedApproxTarget_effect_variation_le hP hΩ.isDensityMatrix
      (le_of_lt hlam0) (le_of_lt hlam1) (le_of_lt hδ0) i hE,
    fun i => unifiedApproxTarget_sSup_effect_variation_le hP hΩ.isDensityMatrix
      (le_of_lt hlam0) (le_of_lt hlam1) (le_of_lt hδ0) i,
    fun i => unifiedApproxTarget_halfTraceNorm_le hP hΩ.isDensityMatrix
      (le_of_lt hlam0) (le_of_lt hlam1) (le_of_lt hδ0) (le_of_lt hδ1) i,
    fun D_phi h_mono => dual_postProcessing_divergence_bounds P hP Ω hΩ.isDensityMatrix
      δ lam hlam0 hlam1 hδ0 hδ_ub hlamδ D_phi h_mono,
    coinWeight_log_likelihood_le hlam0 hlam1 hδ0 hδ1⟩

/-- **Master Theorem I.A' (Simultaneous Interior Parameter & Full-Rank Regime `0 < δ < 1 / (2 - λ)`)**:
    Verifies `δ' ∈ (0, 1)`, `w ∈ (0, 1 / 2)`, faithfulness of all three experiments `T, U, C`, and
    simultaneous exact `CPTPMap` convertibility `U → T` and `C → T`. -/
theorem master_pillar_I_unified_full_rank_regime {d : ℕ}
    (P : Experiment 2 d) (hP : IsValidExperiment P)
    (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : IsFaithfulState Ω)
    {δ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδ0 : 0 < δ) (hδ_lt : δ < 1 / (2 - lam)) :
    depolParam δ lam ∈ Set.Ioo (0 : ℝ) 1 ∧
    coinWeight δ lam ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
    IsFaithfulExperiment (unifiedApproxTarget P Ω δ lam) ∧
    IsFaithfulExperiment (smoothedTarget P Ω δ lam) ∧
    IsFaithfulExperiment (symmetricCoinExp (coinWeight δ lam)) ∧
    ExactConvertible (smoothedTarget P Ω δ lam) (unifiedApproxTarget P Ω δ lam) ∧
    ExactConvertible (symmetricCoinExp (coinWeight δ lam)) (unifiedApproxTarget P Ω δ lam) := by
  have hb := mixing_bounds_of_lt_inv_two_sub hlam0 hlam1 hδ0 hδ_lt
  have hw := coinWeight_mem_Ioo_half hlam0 hlam1 hδ0 hδ_lt
  refine ⟨depolParam_mem_Ioo hlam0 hlam1 hδ0 hδ_lt,
    hw,
    unifiedApproxTarget_isFaithful hP hΩ hlam0 hlam1 hδ0 (le_of_lt hb.2.1),
    smoothedTarget_isFaithful hP hΩ hlam0 hlam1 hδ0 hδ_lt,
    symmetricCoinExp_isFaithful hw.1 (by linarith [hw.2]),
    exactConvertible_smoothedTarget_unifiedApproxTarget P hP Ω hΩ.2 δ lam hlam1 hδ0 hb.1,
    exactConvertible_symmetricCoin_unifiedApproxTarget P hP Ω hΩ.isDensityMatrix δ lam hlam0 hδ0 hb.2.2⟩

/-- **Master Theorem I.B (Half-Order `s → 1/2` Two-Term Retention `-2 log 2` Escape Theorem)**: -/
theorem master_pillar_I_half_order_two_term_escape
    {β : ℝ} (hβ : 0 < β) {s : ℕ → ℝ}
    (hs_range : ∀ᶠ n : ℕ in atTop, s n ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hns : Tendsto (fun n : ℕ => (n : ℝ) * (s n - 1 / 2)) atTop (nhds 0)) :
    (∀ {w : ℝ}, 0 < w → w < 1 → ∀ r : ℝ,
      symBinaryReading r w =
        (1 - w) ^ r * w ^ (1 - r) * (1 + (w / (1 - w)) ^ (2 * (r - 1 / 2)))) ∧
    (∀ {δ₀ lam₀ r : ℝ}, 0 < lam₀ → lam₀ < 1 → 0 < δ₀ → δ₀ < 1 → 1 / 2 ≤ r → r < 1 →
      (1 - δ₀) * (1 - lam₀) ^ (1 / 2 : ℝ) * δ₀ ^ (1 - r) *
        (1 + ((1 - lam₀) * δ₀) ^ (2 * (r - 1 / 2))) ≤
          symBinaryReading r (coinWeight δ₀ lam₀)) ∧
    Tendsto (fun n : ℕ =>
        symBinaryReading (s n)
          (coinWeight (Real.exp (-(n : ℝ) * β)) (1 / ((n : ℝ) + 1))) /
          Real.exp (-(1 - s n) * (n : ℝ) * β))
      atTop (nhds 2) ∧
    Tendsto (fun n : ℕ =>
        symBinaryDivergence (s n)
          (coinWeight (Real.exp (-(n : ℝ) * β)) (1 / ((n : ℝ) + 1))) -
          ((n : ℝ) * β - 2 * Real.log 2))
      atTop (nhds 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        symBinaryDivergence (s n)
          (coinWeight (Real.exp (-(n : ℝ) * β)) (1 / ((n : ℝ) + 1))) ≤
          (n : ℝ) * β - 2 * Real.log 2 + ε) := by
  have hasym := half_order_two_term_escape_asymptotics hβ hs_range hns
  exact ⟨fun hw0 hw1 r => symBinaryReading_eq_factor hw0 hw1 r,
    fun hlam0 hlam1 hδ0 hδ1 hr_ge hr_lt =>
      (symBinaryReading_coinWeight_eq_and_lower_bound hlam0 hlam1 hδ0 hδ1 hr_ge hr_lt).2,
    hasym.1, hasym.2.1, hasym.2.2⟩

/-- **Master Theorem I.C (Decohered Spectral-Truncation Two-Direction Splicing Theorem)**: -/
theorem master_pillar_I_two_direction_spectral_splicing {D : ℕ} (hD : 0 < D)
    {P₀ P₁ A : Fin D → ℝ}
    (hP₀ : IsProbDist D P₀) (hP₁ : IsProbDist D P₁) (hA : IsProbDist D A)
    {δ₀ δ₁ : ℝ}
    (ht₀ : 2 * (D : ℝ) * δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (ht₁ : 2 * (D : ℝ) * δ₁ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hA_err : halfL1Dist A P₀ ≤ δ₀) :
    let t₀ := 2 * (D : ℝ) * δ₀
    let t₁ := 2 * (D : ℝ) * δ₁
    let W₀ := smoothedDist P₀ t₀
    let B := smoothedDist P₁ t₁
    let z := splicingTruncMass P₁ A δ₀ δ₁
    let V₀ := splicedFirstDist P₁ A δ₀ δ₁
    let V₁ := splicedSecondDist P₁ δ₁
    let H := highRegion P₁ A δ₀ δ₁
    let L := lowRegion P₁ A δ₀ δ₁
    (0 < z ∧ z ≤ t₀) ∧
    (IsFullRankDist D V₀ ∧ IsFullRankDist D V₁) ∧
    IsFaithfulExperiment (![diagMatrixOfDist V₀, diagMatrixOfDist V₁]) ∧
    (halfL1Dist V₀ P₀ ≤ (1 + 2 * (D : ℝ)) * δ₀ ∧
      halfL1Dist V₁ P₁ ≤ 2 * (D : ℝ) * δ₁) ∧
    (∀ k : Fin D,
      restrictRegion H W₀ k + restrictRegion L B k ≤ (2 * (D : ℝ) + 4) * V₀ k) ∧
    ((diagMatrixOfDist (restrictRegion H W₀) + diagMatrixOfDist (restrictRegion L B)) ≼ₗ
      (((2 * (D : ℝ) + 4 : ℝ) : ℂ) • diagMatrixOfDist V₀)) ∧
    ∑ k ∈ L, B k ≤ t₀ ∧
    ∑ k ∈ L, W₀ k ≤ 3 * t₀ := by
  have hs := two_direction_spectral_splicing hD hP₀ hP₁ hA ht₀ ht₁ hA_err
  have hloew := two_direction_spectral_splicing_loewner hD hP₀ hP₁ hA ht₀ ht₁ hA_err
  exact ⟨hs.1, hs.2.1, hloew.1, hs.2.2.1, hs.2.2.2.1, hloew.2, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

/-- **Master Theorem I.D (Finite-Dimensional Convex Helly & Hahn–Banach Linear Refutation Theorem)**: -/
theorem master_pillar_I_convex_helly_linear_refutation {m : ℕ} {ℱ : Type*}
    {𝒦 : Set (Fin m → ℝ)} (hK_ne : 𝒦.Nonempty) (hK_conv : Convex ℝ 𝒦) (hK_comp : IsCompact 𝒦)
    {f : ℱ → (Fin m → ℝ) → ℝ}
    (hf_cont : ∀ φ : ℱ, ContinuousOn (f φ) 𝒦)
    (hf_conv : ∀ φ : ℱ, ConvexOn ℝ 𝒦 (f φ)) :
    (¬ ∃ A ∈ 𝒦, ∀ φ : ℱ, f φ A ≤ 0) ↔
    ∃ (k : ℕ) (φ_sub : Fin k → ℱ) (w : Fin k → ℝ) (c : ℝ) (a : (Fin m → ℝ) →ᵃ[ℝ] ℝ),
      1 ≤ k ∧ k ≤ m + 1 ∧ IsProbDist k w ∧ 0 < c ∧
      (∀ A ∈ 𝒦, a A ≤ ∑ l : Fin k, w l * f (φ_sub l) A) ∧
      (∀ A ∈ 𝒦, c ≤ a A) :=
  convex_violation_helly_linear_refutation_iff hK_ne hK_conv hK_comp hf_cont hf_conv

/-- **Master Theorem I.D' (`d_*`-Term Schur-Dimension Specialization `m = d_* - 1`)**: -/
theorem master_pillar_I_schur_dim_linear_refutation {d_star : ℕ} (hd : 1 ≤ d_star) {ℱ : Type*}
    {𝒦 : Set (Fin (d_star - 1) → ℝ)}
    (hK_ne : 𝒦.Nonempty) (hK_conv : Convex ℝ 𝒦) (hK_comp : IsCompact 𝒦)
    {f : ℱ → (Fin (d_star - 1) → ℝ) → ℝ}
    (hf_cont : ∀ φ : ℱ, ContinuousOn (f φ) 𝒦)
    (hf_conv : ∀ φ : ℱ, ConvexOn ℝ 𝒦 (f φ)) :
    (¬ ∃ A ∈ 𝒦, ∀ φ : ℱ, f φ A ≤ 0) ↔
    ∃ (k : ℕ) (φ_sub : Fin k → ℱ) (w : Fin k → ℝ) (c : ℝ)
      (a : (Fin (d_star - 1) → ℝ) →ᵃ[ℝ] ℝ),
      1 ≤ k ∧ k ≤ d_star ∧ IsProbDist k w ∧ 0 < c ∧
      (∀ A ∈ 𝒦, a A ≤ ∑ l : Fin k, w l * f (φ_sub l) A) ∧
      (∀ A ∈ 𝒦, c ≤ a A) :=
  convex_violation_schur_dim_refutation_iff hd hK_ne hK_conv hK_comp hf_cont hf_conv

/-! ## Pillar II Master Theorems -/

/-- **Master Theorem II.A (Explicit Rank-At-Most-Two Hermitian Dual Witness Theorem)**: -/
theorem master_pillar_II_rank_le_two_hermitian_witness {d_U : ℕ} (hdU : 0 < d_U)
    {M_U N_U : Matrix (Fin d_U) (Fin d_U) ℂ} (hMU : IsPD M_U) (hNU : IsPD N_U) :
    operatorPencilRadius hMU hNU = matOpNorm (matSqrtPD hMU * matSqrtPD hNU) ∧
    ∃ x y : Fin d_U → ℂ,
      IsUnitVec x ∧ IsUnitVec y ∧
      let u := matSqrtPD hMU *ᵥ x
      let v := matSqrtPD hNU *ᵥ y
      let T := symOuterWitness u v
      vecInner u v = (operatorPencilRadius hMU hNU : ℂ) ∧
      T.IsHermitian ∧
      LinearMap.range T.mulVecLin ≤ Submodule.span ℂ ({u, v} : Set (Fin d_U → ℂ)) ∧
      T.rank ≤ 2 ∧
      Matrix.trace T = (operatorPencilRadius hMU hNU : ℂ) ∧
      (∀ (d_V : ℕ) {M_V N_V : Matrix (Fin d_V) (Fin d_V) ℂ}
         (hMV : IsPD M_V) (hNV : IsPD N_V) (J : Matrix (Fin d_V) (Fin d_U) ℂ),
        ‖Matrix.trace (T * (Jᴴ * J))‖ ≤
          Real.sqrt (sandwichKappa hMU hMV J * sandwichKappa hNU hNV J) *
            operatorPencilRadius hMV hNV) :=
  ⟨operatorPencilRadius_eq_matOpNorm hMU hNU,
   exists_rank_le_two_hermitian_dual_witness hdU hMU hNU⟩

/-- **Master Theorem II.B (Complex-Coefficient Signed Reconstruction Transfer Theorem)**: -/
theorem master_pillar_II_complex_signed_reconstruction
    {d_U : ℕ} {ι : Type*} [Fintype ι]
    {T : Matrix (Fin d_U) (Fin d_U) ℂ} (hT : T.IsHermitian)
    {r_U_pow : ℝ} (htr : Matrix.trace T = (r_U_pow : ℂ))
    {d_V : ι → ℕ} (J : (j : ι) → Matrix (Fin (d_V j)) (Fin d_U) ℂ)
    (κ r_V_pow : ι → ℝ)
    (hbranch : ∀ j : ι, ‖Matrix.trace (T * ((J j)ᴴ * J j))‖ ≤ κ j * r_V_pow j)
    (t : ι → ℂ)
    (hdecomp : ∑ j : ι, t j • ((J j)ᴴ * J j) = (1 : Matrix (Fin d_U) (Fin d_U) ℂ)) :
    r_U_pow ≤ ∑ j : ι, ‖t j‖ * κ j * r_V_pow j :=
  signed_reconstruction_bound_of_hermitian_witness hT htr J κ r_V_pow hbranch t hdecomp

/-- **Master Theorem II.B' (End-to-End Spectral-Kernel Signed Reconstruction Bound)**: -/
theorem master_pillar_II_spectral_kernel_signed_reconstruction
    {d_U : ℕ} (hdU : 0 < d_U)
    {M_U N_U : Matrix (Fin d_U) (Fin d_U) ℂ} (hMU : IsPD M_U) (hNU : IsPD N_U)
    {ι : Type*} [Fintype ι] {d_V : ι → ℕ}
    {M_V N_V : (j : ι) → Matrix (Fin (d_V j)) (Fin (d_V j)) ℂ}
    (hMV : ∀ j : ι, IsPD (M_V j)) (hNV : ∀ j : ι, IsPD (N_V j))
    (J : (j : ι) → Matrix (Fin (d_V j)) (Fin d_U) ℂ)
    (t : ι → ℂ)
    (hdecomp : ∑ j : ι, t j • ((J j)ᴴ * J j) = (1 : Matrix (Fin d_U) (Fin d_U) ℂ)) :
    operatorPencilRadius hMU hNU ≤
      ∑ j : ι, ‖t j‖ *
        Real.sqrt (sandwichKappa hMU (hMV j) (J j) * sandwichKappa hNU (hNV j) (J j)) *
        operatorPencilRadius (hMV j) (hNV j) :=
  operatorPencilRadius_signed_reconstruction_bound hdU hMU hNU hMV hNV J t hdecomp

/-- **Master Theorem II.C (Graded Symmetric-Power Matrix-Unit Rank-One Character & `m`-Fold Extension)**: -/
theorem master_pillar_II_graded_rank_one_character_and_tensor_power {d : ℕ}
    (χ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ) :
    (∀ i j k l : Fin d,
      symTwoProd (matUnit i j) (matUnit k l) = symTwoProd (matUnit i l) (matUnit k j)) ∧
    ((∀ i j k l : Fin d,
        χ (matUnit i j) * χ (matUnit k l) = χ (matUnit i l) * χ (matUnit k j)) ↔
      (∃ u v : Fin d → ℂ, ∀ K : Matrix (Fin d) (Fin d) ℂ, χ K = vecInner u (K *ᵥ v))) ∧
    (∀ (u v : Fin d → ℂ) (m : ℕ) (K : Fin m → Matrix (Fin d) (Fin d) ℂ),
      (∏ r : Fin m, vecInner u (K r *ᵥ v)) =
        vecInner (vecTensorPow u m) (matTensorTuple K *ᵥ vecTensorPow v m)) :=
  ⟨fun i j k l => symTwoProd_matUnit_swap_cols i j k l,
   graded_matrix_unit_character_rank_one_iff χ,
   fun u v _ K => (vecInner_vecTensorPow_matTensorTuple u v K).symm⟩

/-- **Master Theorem II.D (Tensor–Direct-Sum Minimum-Ratio Single-Object Splicing Theorem)**: -/
theorem master_pillar_II_tensor_directSum_min_ratio_splicing
    {Obj : Type*} (S : SpectralTopSystem Obj)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : ι → Obj) :
    let U_tot := S.splicedNumerator U
    let V_tot := S.splicedDenominator U V
    S.r U_tot / S.r V_tot =
      Finset.inf' Finset.univ Finset.univ_nonempty (fun j => S.r (U j) / S.r (V j)) ∧
    ((∀ j : ι, 1 < S.r (U j) / S.r (V j)) ↔ 1 < S.r U_tot / S.r V_tot) :=
  tensor_directSum_min_ratio_splicing S U V

/-- **Master Theorem II.D' (Concrete Positive-Definite Spectral-Kernel Minimum-Ratio Splicing Instance)**: -/
theorem master_pillar_II_concrete_diag_spectral_kernel_min_splicing
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (U V : ι → PositiveDiagSpectralKernel) :
    let S := diagSpectralKernelSystem
    let U_tot := S.splicedNumerator U
    let V_tot := S.splicedDenominator U V
    operatorPencilRadius U_tot.isPD_M U_tot.isPD_N / operatorPencilRadius V_tot.isPD_M V_tot.isPD_N =
      Finset.inf' Finset.univ Finset.univ_nonempty
        (fun j => operatorPencilRadius (U j).isPD_M (U j).isPD_N /
          operatorPencilRadius (V j).isPD_M (V j).isPD_N) ∧
    ((∀ j : ι, 1 < operatorPencilRadius (U j).isPD_M (U j).isPD_N /
        operatorPencilRadius (V j).isPD_M (V j).isPD_N) ↔
      1 < operatorPencilRadius U_tot.isPD_M U_tot.isPD_N /
        operatorPencilRadius V_tot.isPD_M V_tot.isPD_N) :=
  tensor_directSum_min_ratio_splicing diagSpectralKernelSystem U V

end ExpErrorSpectralKernel.Master
