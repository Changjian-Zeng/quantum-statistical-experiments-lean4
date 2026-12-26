module

public import CatalystCenterPetz.Basic
public import CatalystCenterPetz.FixedPointCommutant
public import CatalystCenterPetz.SpectralLoewnerCalculus
public import CatalystCenterPetz.StarAlgebraBlockDecomp
public import CatalystCenterPetz.CatalystBootstrapLemmas
public import CatalystCenterPetz.CatalystCenterReduction
public import CatalystCenterPetz.UniversalPetzBound
public import CatalystCenterPetz.LoewnerDataProcessingEquiv

/-!
# Master Operator-Algebraic Pillars of Unified Quantum Statistical Experiments

This top-level module aggregates and exports the two complete, machine-checked operator-algebraic
pillars of the unified theory of finite-dimensional quantum statistical experiments, together with
non-vacuous concrete witnesses and landmark operator-inequality corollaries:

## Pillar I — Star-Algebra Central Decomposition and Fixed-Point Commutant for Quantum Catalysts

1. **Invariant Projection Sum-of-Squares and Automatic Reducibility**:
   - `master_invariant_projection_auto_reducibility`: for any channel `U : CPTPMap d d` and any
     orthogonal projection `P` with invariant range (`∀ α, (1 - P) * U.K α * P = 0`), proves the
     exact sum-of-squares defect identity
     `U.dualApply P - P = ∑ α, (1 - P) * (U.K α)ᴴ * P * (U.K α) * (1 - P)`, subharmonicity
     `P ≼ₗ U.dualApply P`, and two-sided Kraus reduction `∀ α, P * U.K α = U.K α * P` in the
     presence of a faithful fixed operator `ρ ≻ 0`.
   - `master_joint_invariant_projection_auto_reducibility`: extends automatic two-sided reduction
     to families of channels sharing a common Kraus linear span with jointly full-rank positive
     semidefinite fixed operators (`IsPD (∑ i, K i)`).
2. **Heisenberg Multiplicative Defect and Fixed-Point Commutant**:
   - `master_heisenberg_fixed_point_commutant`: for every `Z ∈ M_d(ℂ)`, establishes the general
     sum-of-squares identity for `U.dualApply (Zᴴ * Z)` and proves that under any faithful fixed
     state `ρ ≻ 0` (`U.apply ρ = ρ`), `U.dualApply Z = Z ↔ ∀ α, Z * U.K α = U.K α * Z`.
3. **Central Projective Measurement Realizability and Exact Asymptotic Rate Reduction**:
   - `master_central_measurement_realizability`: explicit finite-Kraus joint realization
     `centralMeasureActCPTP` and asymptotic lower bound `⨅ j, R_{S_j}(X, Y) ≤ R_K(X, Y)`.
   - `master_catalyst_center_rate_decomposition`: exact asymptotic catalytic conversion rate
     formula `R_K(X, Y) = ⨅ j : Fin D.m, R_{S_j}(X, Y)` over the minimal central projections of
     the catalyst star-algebra, together with `master_no_catalytic_gain_full_active_block`,
     `master_no_catalytic_gain_single_central_block`,
     `master_no_catalytic_gain_common_support_vector`, and concrete contrasting witnesses
     `witness_classical_flag_catalyst_infinite_rate` (`R_K(X, Y) = ⊤`) vs.
     `witness_faithful_catalyst_no_rate_gain` (`R_K(X, Y) = R(X, Y)`).

## Pillar II — Universal Petz Upper Bound and Slotwise Loewner–CPTP Data-Processing Equivalence

4. **Unit-Vector Geometric Bound to Hilbert–Schmidt Norm Bound**:
   - `master_hs_norm_holder_from_unit_vector_bound`: derives both squared and unsquared
     Hilbert–Schmidt Holder inequalities for `T * Y^{1/2}` from single-vector quadratic bounds.
5. **Quantum Neyman–Pearson / Audenaert Bound and Universal Petz Quasi-Relative Entropy Bound**:
   - `master_quantum_neyman_pearson_audenaert_bound`: proves
     `Re Tr(E * U) + Re Tr((1 - E) * V) ≤ Re Tr(U^s * V^{1 - s})` for `E = Π_{≤ 0}(U - V)`.
   - `master_universal_petz_upper_bound`: proves `Φ_M(P, Q) ≤ Re Tr(P^s * Q^{1 - s})` for EVERY
     `M : CircleTreeMatrixFunctional s h` (`0 < s < 1`, `0 < h ≤ 1`) without assuming prior
     data-processing monotonicity, witnessed and shown sharp by the noncommutative Kubo–Ando
     operator geometric mean (`witness_kubo_ando_geom_mean_petz_bound` and
     `witness_kubo_ando_petz_bound_sharp_self`).
6. **Stinespring Operator Domination and Slotwise Loewner `↔` Global `CPTPMap` Equivalence**:
   - `master_stinespring_isometry_loewner_domination` and
     `master_choi_rank_bounded_stinespring_isometry`: proves `V * X * Vᴴ ≼ₗ d_out • (Y ⊗ₘ 1)` and
     constructs Choi-spectral Stinespring dilations of environment dimension `d₁ * d₂`.
   - `master_slotwise_loewner_iff_cptp_data_processing`: proves the exact equivalence
     `IsSlotwiseLoewnerMonotone F ↔ IsCPTPDataProcessingMonotone F`, directly yielding an
     operator-domination proof of the Lieb–Petz affinity data-processing inequality
     (`witness_lieb_petz_affinity_cptp_data_processing`) for all `0 < s < 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace CatalystCenterPetz

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate ENNReal

/-! ## 1. Pillar I Master Exports — Fixed-Point Commutant and Catalyst Center Rate Reduction -/

/-- **Master Theorem A-1 (`master_invariant_projection_auto_reducibility`)**:
    Exact sum-of-squares defect identity, Heisenberg subharmonicity `P ≼ₗ U*(P)`, and faithful
    fixed-point two-sided Kraus reducibility for any range-invariant orthogonal projection `P`. -/
theorem master_invariant_projection_auto_reducibility {d : ℕ} (U : CPTPMap d d)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P)
    (hinv : ∀ α : Fin U.r, (1 - P) * (U.K α) * P = 0) :
    (U.dualApply P - P =
      ∑ α : Fin U.r, (1 - P) * (U.K α)ᴴ * P * (U.K α) * (1 - P)) ∧
    (P ≼ₗ U.dualApply P) ∧
    (∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsPD ρ → U.apply ρ = ρ →
      (∀ α : Fin U.r, (1 - P) * (U.K α)ᴴ * P = 0) ∧
      (∀ α : Fin U.r, P * (U.K α) = (U.K α) * P)) :=
  ⟨invariant_proj_dual_sub_eq_sum_sq U hP hinv,
   invariant_proj_loewner_le_dualApply U hP hinv,
   fun hρ hfix => invariant_proj_commutes_of_faithful_fixed_state U hρ hfix hP hinv⟩

/-- **Master Theorem A-2 (`master_joint_invariant_projection_auto_reducibility`)**:
    Joint full-support automatic two-sided reducibility across a multi-hypothesis family of
    channels `{U_i}` whose Kraus operators share a common linear span and fix positive semidefinite
    catalyst states `{K_i}` with `IsPD (∑ i, K i)`. -/
theorem master_joint_invariant_projection_auto_reducibility
    {h d : ℕ} {ι : Type*}
    (U : Fin h → CPTPMap d d)
    (K : Fin h → Matrix (Fin d) (Fin d) ℂ)
    (hK_psd : ∀ i : Fin h, IsPSD (K i))
    (hK_fix : ∀ i : Fin h, (U i).apply (K i) = K i)
    (hK_full : IsPD (∑ i : Fin h, K i))
    (M : ι → Matrix (Fin d) (Fin d) ℂ)
    (hspan : ∀ i : Fin h,
      Submodule.span ℂ (Set.range (U i).K) = Submodule.span ℂ (Set.range M))
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P)
    (hinv : ∀ ν : ι, (1 - P) * M ν * P = 0) :
    (∀ ν : ι, P * M ν = M ν * P) ∧
    (∀ (i : Fin h) (α : Fin (U i).r), P * (U i).K α = (U i).K α * P) :=
  joint_invariant_proj_commutes_of_common_span_and_full_support
    U K hK_psd hK_fix hK_full M hspan hP hinv

/-- **Master Theorem B (`master_heisenberg_fixed_point_commutant`)**:
    General Heisenberg multiplicative-defect sum-of-squares identity, Kadison–Schwarz fixed-point
    subharmonicity, and the Frigerio–Verri / Lindblad–Kribs commutant equivalence
    `U*(Z) = Z ↔ ∀ α, Z * U.K α = U.K α * Z` under any faithful fixed state `ρ ≻ 0`. -/
theorem master_heisenberg_fixed_point_commutant {d : ℕ} (U : CPTPMap d d)
    (Z : Matrix (Fin d) (Fin d) ℂ) :
    ((∑ α : Fin U.r, (Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z)) =
      U.dualApply (Zᴴ * Z) - U.dualApply (Zᴴ) * Z - Zᴴ * U.dualApply Z + Zᴴ * Z) ∧
    (U.dualApply Z = Z →
      U.dualApply (Zᴴ) = Zᴴ ∧ (Zᴴ * Z ≼ₗ U.dualApply (Zᴴ * Z))) ∧
    (∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsPD ρ → U.apply ρ = ρ →
      (U.dualApply Z = Z ↔ ∀ α : Fin U.r, Z * U.K α = U.K α * Z)) :=
  ⟨dual_multiplicative_defect_sum_sq U Z,
   fun hZ => ⟨(dual_kadison_schwarz_of_fixed_point U hZ).1,
              (dual_kadison_schwarz_of_fixed_point U hZ).2.2⟩,
   fun hρ hfix => heisenberg_fixed_iff_commutes_with_kraus U hρ hfix Z⟩

/-- **Master Theorem I-2a (`master_central_measurement_realizability`)**:
    Forward single-shot exact catalytic conversion via explicit projective central-measurement
    channel `centralMeasureActCPTP` and asymptotic rate lower bound
    `⨅ j : Fin m, R_{S_j}(X, Y) ≤ R_K(X, Y)`. -/
theorem master_central_measurement_realizability {h d₁ d₂ d_c m : ℕ}
    (hd₂ : 0 < d₂)
    (X : Experiment h d₁) (Y : Experiment h d₂) (K : Experiment h d_c)
    (hY : IsValidExperiment Y) (hK : IsValidExperiment K)
    (D : CatalystCentralDecomp K m) :
    ((∀ j : Fin m, (D.activeSet j).Nonempty → SubsetExactConvertible (D.activeSet j) X Y) →
      CatalyticConvertibleWith X Y K) ∧
    ((⨅ j : Fin m, subsetAsymptoticRate (D.activeSet j) X Y) ≤
      catalyticAsymptoticRate X Y K) :=
  ⟨catalyticConvertibleWith_of_activeSet_convertible hd₂ hK D,
   catalyticAsymptoticRate_ge_iInf_activeSet hd₂ X Y K hY hK D⟩

/-- **Master Theorem I-2b (`master_catalyst_center_rate_decomposition`)**:
    For every faithful quantum statistical experiment `X : Experiment h d₁` with pairwise distinct
    hypotheses (`Function.Injective X`), every valid target experiment `Y : Experiment h d₂`
    (`0 < d₂`), and every valid finite-dimensional catalyst experiment `K : Experiment h d_c`
    equipped with a minimal central projection decomposition `D : MinimalCatalystCentralDecomp K`
    of `starGenSet K` (which always exists whenever `0 < d_c` by
    `exists_minimalCatalystCentralDecomp`), the exact asymptotic catalytic conversion rate equals
    the minimum of the unassisted subset rates over the central active sets `S_j`:
    `R_K(X, Y) = ⨅ j : Fin D.m, R_{S_j}(X, Y)`. -/
theorem master_catalyst_center_rate_decomposition {h d₁ d₂ d_c : ℕ}
    (hd₂ : 0 < d₂)
    (X : Experiment h d₁) (hX_faith : IsFaithfulExperiment X) (hX_inj : Function.Injective X)
    (Y : Experiment h d₂) (hY : IsValidExperiment Y)
    (K : Experiment h d_c) (hK : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K) :
    catalyticAsymptoticRate X Y K =
      ⨅ j : Fin D.m, subsetAsymptoticRate (D.activeSet j) X Y :=
  catalyst_center_rate_decomposition hd₂ X hX_faith hX_inj Y hY K hK D

/-- **Master Corollary I-2c (`master_no_catalytic_gain_full_active_block`)**:
    If some minimal central block `j₀` is active on all `h` hypotheses (`D.activeSet j₀ = univ`),
    then `R_K(X, Y) = R(X, Y)`. -/
theorem master_no_catalytic_gain_full_active_block {h d₁ d₂ d_c : ℕ}
    (hd₂ : 0 < d₂)
    (X : Experiment h d₁) (hX_faith : IsFaithfulExperiment X) (hX_inj : Function.Injective X)
    (Y : Experiment h d₂) (hY : IsValidExperiment Y)
    (K : Experiment h d_c) (hK : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K)
    {j₀ : Fin D.m} (hfull : D.activeSet j₀ = Finset.univ) :
    catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y :=
  no_catalytic_gain_of_full_active_block hd₂ X hX_faith hX_inj Y hY K hK D hfull

/-- **Master Corollary I-2d (`master_no_catalytic_gain_single_central_block`)**:
    If the catalyst star-algebra has a trivial center (`D.m = 1`, e.g. an irreducible catalyst
    algebra), then `R_K(X, Y) = R(X, Y)`. -/
theorem master_no_catalytic_gain_single_central_block {h d₁ d₂ d_c : ℕ}
    (hd₂ : 0 < d₂)
    (X : Experiment h d₁) (hX_faith : IsFaithfulExperiment X) (hX_inj : Function.Injective X)
    (Y : Experiment h d₂) (hY : IsValidExperiment Y)
    (K : Experiment h d_c) (hK : IsValidExperiment K)
    (D : MinimalCatalystCentralDecomp K)
    (hsingle : D.m = 1) :
    catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y :=
  no_catalytic_gain_of_single_central_block hd₂ X hX_faith hX_inj Y hY K hK D hsingle

/-- **Master Corollary I-2e (`master_no_catalytic_gain_common_support_vector`)**:
    If there exists a nonzero vector `v ∈ ℂ^{d_c}` lying in the support (range) of every catalyst
    state `K_i` (`∀ i, ∃ u, K i *ᵥ u = v`), then `R_K(X, Y) = R(X, Y)`. -/
theorem master_no_catalytic_gain_common_support_vector {h d₁ d₂ d_c : ℕ}
    (hd_c : 0 < d_c) (hd₂ : 0 < d₂)
    (X : Experiment h d₁) (hX_faith : IsFaithfulExperiment X) (hX_inj : Function.Injective X)
    (Y : Experiment h d₂) (hY : IsValidExperiment Y)
    (K : Experiment h d_c) (hK : IsValidExperiment K)
    {v : Fin d_c → ℂ} (hv_ne : v ≠ 0)
    (hsupp : ∀ i : Fin h, ∃ u : Fin d_c → ℂ, K i *ᵥ u = v) :
    catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y :=
  no_catalytic_gain_of_common_support_vector hd_c hd₂ X hX_faith hX_inj Y hY K hK hv_ne hsupp

/-! ### Concrete Non-Vacuity Witnesses for Pillar I -/

/-- Orthogonal computational-basis projector `|b⟩⟨b| ∈ M_2(ℂ)` (`b ∈ Fin 2`). -/
def basisProj2 (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c => if r = b ∧ c = b then 1 else 0

lemma isOrthProj_basisProj2 (b : Fin 2) : IsOrthProj (basisProj2 b) := by
  refine ⟨?_, ?_⟩
  · ext r c
    simp only [basisProj2, conjTranspose_apply, Matrix.of_apply]
    by_cases hr : r = b <;> by_cases hc : c = b <;> simp [hr, hc]
  · ext r c
    simp only [basisProj2, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single b]
    · by_cases hr : r = b <;> by_cases hc : c = b <;> simp [hr, hc]
    · intro k _ hkb
      simp [hkb]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ b))

lemma trace_basisProj2 (b : Fin 2) : Matrix.trace (basisProj2 b) = 1 := by
  simp only [Matrix.trace, Matrix.diag, basisProj2, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro k _ hkb; simp [hkb]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ b))

lemma basisProj2_mul_of_ne {b₁ b₂ : Fin 2} (hne : b₁ ≠ b₂) :
    basisProj2 b₁ * basisProj2 b₂ = 0 := by
  ext r c
  simp only [basisProj2, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = b₁
  · subst hk; simp [hne]
  · simp [hk]

lemma basisProj2_sum : ∑ b : Fin 2, basisProj2 b = 1 := by
  rw [Fin.sum_univ_two]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [basisProj2]

/-- Concrete two-level orthogonal classical-flag catalyst `K_0 = |0⟩⟨0|`, `K_1 = |1⟩⟨1|`. -/
def classicalFlagCatalyst2 : Experiment 2 2 := basisProj2

lemma isValidExperiment_classicalFlagCatalyst2 :
    IsValidExperiment classicalFlagCatalyst2 :=
  fun b => ⟨(isOrthProj_basisProj2 b).isPSD, trace_basisProj2 b⟩

/-- Canonical central decomposition `{|0⟩⟨0|, |1⟩⟨1|}` of `classicalFlagCatalyst2`. -/
def classicalFlagCentralDecomp2 : CatalystCentralDecomp classicalFlagCatalyst2 2 where
  hm_pos := by decide
  P := basisProj2
  P_orth := isOrthProj_basisProj2
  P_disj := fun _ _ hne => basisProj2_mul_of_ne hne
  P_sum := basisProj2_sum
  P_comm := fun i j => by
    dsimp only [classicalFlagCatalyst2]
    by_cases h : j = i
    · subst h; rfl
    · rw [basisProj2_mul_of_ne h, basisProj2_mul_of_ne (Ne.symm h)]

/-- **Pillar I Concrete Witness 1 (`witness_classical_flag_catalyst_infinite_rate`)**:
    For ANY two-hypothesis valid source experiment `X : Experiment 2 d₁` and ANY two-hypothesis
    valid target experiment `Y : Experiment 2 d₂` (`0 < d₂`), the orthogonal flag catalyst
    `classicalFlagCatalyst2` has singleton central active sets `{0}` and `{1}`, thereby achieving
    exact single-shot catalytic convertibility `CatalyticConvertibleWith X Y classicalFlagCatalyst2`
    and infinite asymptotic catalytic conversion rate
    `catalyticAsymptoticRate X Y classicalFlagCatalyst2 = ⊤`! -/
theorem witness_classical_flag_catalyst_infinite_rate {d₁ d₂ : ℕ} (hd₂ : 0 < d₂)
    (X : Experiment 2 d₁) (hX : IsValidExperiment X)
    (Y : Experiment 2 d₂) (hY : IsValidExperiment Y) :
    CatalyticConvertibleWith X Y classicalFlagCatalyst2 ∧
    catalyticAsymptoticRate X Y classicalFlagCatalyst2 = ⊤ := by
  have hact : ∀ j : Fin 2, classicalFlagCentralDecomp2.activeSet j = {j} := by
    intro j
    ext i
    unfold CatalystCentralDecomp.activeSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change Matrix.trace (basisProj2 j * basisProj2 i) ≠ 0 ↔ i = j
    by_cases hij : i = j
    · subst hij
      rw [(isOrthProj_basisProj2 i).2, trace_basisProj2]
      exact ⟨fun _ => rfl, fun _ => one_ne_zero⟩
    · rw [basisProj2_mul_of_ne (Ne.symm hij), trace_zero]
      exact ⟨fun h => False.elim (h rfl), fun h => False.elim (hij h)⟩
  have hsingle_sub : ∀ {a b : ℕ} (U : Experiment 2 a) (V : Experiment 2 b),
      IsValidExperiment U → IsValidExperiment V →
      ∀ j : Fin 2, SubsetExactConvertible ({j} : Finset (Fin 2)) U V := by
    intro a b U V hU hV j
    refine ⟨constStateCPTP a (V j) (hV j), fun i hi => ?_⟩
    have hij : i = j := Finset.mem_singleton.mp hi
    subst hij
    rw [constStateCPTP_apply, (hU i).2, one_smul]
  have hshot : CatalyticConvertibleWith X Y classicalFlagCatalyst2 := by
    refine (master_central_measurement_realizability hd₂ X Y classicalFlagCatalyst2
      hY isValidExperiment_classicalFlagCatalyst2 classicalFlagCentralDecomp2).1 fun j _ => ?_
    rw [hact j]
    exact hsingle_sub X Y hX hY j
  have hrate_singleton : ∀ j : Fin 2, subsetAsymptoticRate ({j} : Finset (Fin 2)) X Y = ⊤ := by
    intro j
    have hge_nat : ∀ M : ℕ,
        ENNReal.ofReal (M : ℝ) ≤ subsetAsymptoticRate ({j} : Finset (Fin 2)) X Y := by
      intro M
      have hconv_1M : SubsetExactConvertible ({j} : Finset (Fin 2))
          (expTensorPow X 1) (expTensorPow Y M) :=
        hsingle_sub (expTensorPow X 1) (expTensorPow Y M)
          (isValidExperiment_expTensorPow hX 1) (isValidExperiment_expTensorPow hY M) j
      have h1 := single_block_le_subsetAsymptoticRate ({j} : Finset (Fin 2)) X Y
        (fun i _ => (hX i).2) Nat.one_pos hconv_1M
      simpa only [Nat.cast_one, div_one] using h1
    by_contra hne
    let M : ℕ := Nat.floor (subsetAsymptoticRate ({j} : Finset (Fin 2)) X Y).toReal + 1
    have hle := hge_nat M
    rw [← ENNReal.ofReal_toReal hne] at hle
    have hle_r : (M : ℝ) ≤ (subsetAsymptoticRate ({j} : Finset (Fin 2)) X Y).toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    have hlt_r : (subsetAsymptoticRate ({j} : Finset (Fin 2)) X Y).toReal < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
    linarith
  have hlow := (master_central_measurement_realizability hd₂ X Y classicalFlagCatalyst2
    hY isValidExperiment_classicalFlagCatalyst2 classicalFlagCentralDecomp2).2
  have hiInf_top :
      (⨅ j : Fin 2, subsetAsymptoticRate (classicalFlagCentralDecomp2.activeSet j) X Y) = ⊤ := by
    simp_rw [hact, hrate_singleton]
    simp
  rw [hiInf_top, top_le_iff] at hlow
  exact ⟨hshot, hlow⟩

/-- **Pillar I Concrete Witness 2 (`witness_faithful_catalyst_no_rate_gain`)**:
    In sharp contrast to `witness_classical_flag_catalyst_infinite_rate`, ANY full-rank faithful
    catalyst experiment `K : Experiment h d_c` (`0 < d_c`, `IsFaithfulExperiment K`) admits a
    common nonzero support vector across all hypotheses and therefore yields zero asymptotic rate
    gain: `catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y`! -/
theorem witness_faithful_catalyst_no_rate_gain {h d₁ d₂ d_c : ℕ}
    (hd_c : 0 < d_c) (hd₂ : 0 < d₂)
    (X : Experiment h d₁) (hX_faith : IsFaithfulExperiment X) (hX_inj : Function.Injective X)
    (Y : Experiment h d₂) (hY : IsValidExperiment Y)
    (K : Experiment h d_c) (hK_faith : IsFaithfulExperiment K) :
    catalyticAsymptoticRate X Y K = unassistedAsymptoticRate X Y := by
  let e₀ : Fin d_c → ℂ := Pi.single ⟨0, hd_c⟩ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, hd_c⟩
    simp [e₀] at h1
  refine master_no_catalytic_gain_common_support_vector hd_c hd₂ X hX_faith hX_inj Y hY K
    (fun i => (hK_faith i).isDensityMatrix) he₀_ne fun i => ?_
  let K_inv : Matrix (Fin d_c) (Fin d_c) ℂ := matPosRpow (K i) (-1)
  have hmul_inv : K i * K_inv = 1 := by
    have h1 : matPosRpow (K i) 1 * matPosRpow (K i) (-1) = 1 :=
      self_mul_matPosRpow_neg (hK_faith i).1 1
    rwa [matPosRpow_one_of_isPSD (hK_faith i).1.isPSD] at h1
  refine ⟨K_inv *ᵥ e₀, ?_⟩
  rw [mulVec_mulVec, hmul_inv, one_mulVec]

/-! ## 2. Pillar II Master Exports — Universal Petz Bound and Loewner–CPTP Equivalence -/

/-- **Master Theorem C (`master_hs_norm_holder_from_unit_vector_bound`)**:
    Single-vector quadratic geometric bound `Re ⟨v, Y v⟩ ≤ (Re ⟨v, A v⟩)^{h s} (Re ⟨v, B v⟩)^{h (1 - s)}`
    on unit vectors implies both the squared and unsquared Hilbert–Schmidt Holder inequalities for
    `T * Y^{1/2}` across all rectangular or square matrices `T ∈ M_{r × L}(ℂ)`. -/
theorem master_hs_norm_holder_from_unit_vector_bound {r L : ℕ} {s h : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < 1) (hh_pos : 0 < h) (hh_le : h ≤ 1)
    {A B Y : Matrix (Fin L) (Fin L) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hY : IsPSD Y)
    (hunit : ∀ v : Fin L → ℂ, (vecQuad 1 v).re = 1 →
      (vecQuad Y v).re ≤ ((vecQuad A v).re) ^ (h * s) * ((vecQuad B v).re) ^ (h * (1 - s)))
    (T : Matrix (Fin r) (Fin L) ℂ) :
    (hsNormSq (T * matPosRpow Y (1 / 2)) ≤
      (hsNormSq (T * matPosRpow A (1 / 2))) ^ (h * s) *
      (hsNormSq (T * matPosRpow B (1 / 2))) ^ (h * (1 - s)) *
      (hsNormSq T) ^ (1 - h)) ∧
    (hsNorm (T * matPosRpow Y (1 / 2)) ≤
      (hsNorm (T * matPosRpow A (1 / 2))) ^ (h * s) *
      (hsNorm (T * matPosRpow B (1 / 2))) ^ (h * (1 - s)) *
      (hsNorm T) ^ (1 - h)) :=
  ⟨hs_norm_sq_holder_of_unit_vec_bound hs_pos hs_lt hh_pos hh_le hA hB hY hunit T,
   hs_norm_holder_of_unit_vec_bound hs_pos hs_lt hh_pos hh_le hA hB hY hunit T⟩

/-- **Master Theorem D-1 (`master_quantum_neyman_pearson_audenaert_bound`)**:
    Quantum Neyman–Pearson / Audenaert spectral projection bound: for ANY positive semidefinite
    matrices `U, V ∈ M_L(ℂ)` and `0 < s < 1`, the nonpositive spectral orthogonal projection
    `E = nonposSpecProj (hU.1.sub hV.1)` satisfies
    `Re Tr(E * U) + Re Tr((1 - E) * V) ≤ Re Tr(U^s * V^{1 - s})`. -/
theorem master_quantum_neyman_pearson_audenaert_bound {L : ℕ}
    {U V : Matrix (Fin L) (Fin L) ℂ} (hU : IsPSD U) (hV : IsPSD V)
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1) :
    let E := nonposSpecProj (hU.1.sub hV.1)
    (Matrix.trace (E * U)).re + (Matrix.trace ((1 - E) * V)).re ≤
      (Matrix.trace (matPosRpow U s * matPosRpow V (1 - s))).re :=
  quantum_neyman_pearson_audenaert_psd hU hV hs_pos hs_lt

/-- **Master Theorem D-2 (`master_universal_petz_upper_bound`)**:
    For EVERY `0 < s < 1`, `0 < h ≤ 1`, EVERY `M : CircleTreeMatrixFunctional s h` (without
    assuming prior data-processing monotonicity!), EVERY dimension `d : ℕ`, and EVERY pair of
    strictly positive definite matrices `P, Q ∈ M_d(ℂ)`:
    `Φ_M(P, Q) := Re Tr(M(P, Q)^{1 / h}) ≤ Re Tr(P^s * Q^{1 - s})`. -/
theorem master_universal_petz_upper_bound {s h : ℝ}
    (M : CircleTreeMatrixFunctional s h)
    {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsPD P) (hQ : IsPD Q) :
    petzFunctional M P Q ≤
      (Matrix.trace (matPosRpow P s * matPosRpow Q (1 - s))).re :=
  universal_petz_upper_bound M hP hQ

/-- **Master Theorem E (`master_stinespring_isometry_loewner_domination`)**:
    Bipartite partial-trace and Stinespring isometry Loewner operator domination: for any
    isometry `V : Matrix (Fin (d_out * d_env)) (Fin d_in) ℂ` (`Vᴴ * V = 1`) and any positive
    semidefinite matrix `X ∈ M_{d_in}(ℂ)`,
    `V * X * Vᴴ ≼ₗ d_out • (partialTraceRight d_out d_env (V * X * Vᴴ) ⊗ₘ 1_{d_env})`. -/
theorem master_stinespring_isometry_loewner_domination {d_in d_out d_env : ℕ}
    (V : Matrix (Fin (d_out * d_env)) (Fin d_in) ℂ) (hV : Vᴴ * V = 1)
    {X : Matrix (Fin d_in) (Fin d_in) ℂ} (hX : IsPSD X) :
    V * X * Vᴴ ≼ₗ ((d_out : ℝ) : ℂ) •
      (partialTraceRight d_out d_env (V * X * Vᴴ) ⊗ₘ (1 : Matrix (Fin d_env) (Fin d_env) ℂ)) :=
  stinespring_isometry_loewner_domination V hV hX

/-- **Master Theorem E-Choi (`master_choi_rank_bounded_stinespring_isometry`)**:
    Every finite-Kraus channel `Ψ : CPTPMap d₁ d₂` admits a Choi-spectral Stinespring isometry
    with environment dimension `d₁ * d₂` (independent of the raw Kraus count `Ψ.r`). -/
theorem master_choi_rank_bounded_stinespring_isometry {d₁ d₂ : ℕ} (Ψ : CPTPMap d₁ d₂) :
    ∃ V : Matrix (Fin (d₂ * (d₁ * d₂))) (Fin d₁) ℂ,
      Vᴴ * V = 1 ∧
      ∀ ρ : Matrix (Fin d₁) (Fin d₁) ℂ,
        partialTraceRight d₂ (d₁ * d₂) (V * ρ * Vᴴ) = Ψ.apply ρ :=
  exists_choi_stinespring_isometry Ψ

/-- **Master Theorem F (`master_slotwise_loewner_iff_cptp_data_processing`)**:
    For EVERY positive-definite-domain experiment functional `F : ExperimentFunctional h w`
    (nonnegative, jointly unitarily invariant, direct-sum additive, tensor-product multiplicative,
    and homogeneous of normalized nonnegative power weights `w_i ≥ 0`, `∑_i w_i = 1`),
    slotwise Loewner monotonicity is equivalent to global common `CPTPMap` data-processing
    monotonicity (without any topological continuity hypothesis on `F`!). -/
theorem master_slotwise_loewner_iff_cptp_data_processing {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) :
    IsSlotwiseLoewnerMonotone F ↔ IsCPTPDataProcessingMonotone F :=
  slotwise_loewner_mono_iff_cptp_data_processing F

/-! ## 3. Concrete Noncommutative Witnesses & Landmark Applications for Pillar II -/

/-! ### 3A. Kubo–Ando Operator Geometric Mean `P #_{1/2} Q` as a Sharp Circle-Tree Functional -/

/-- Elementary real-part Cauchy–Schwarz inequality on `ℂ^d`:
    `Re (star x ⬝ᵥ y) ≤ √(Re ⟨x, 1 x⟩) * √(Re ⟨y, 1 y⟩)`. -/
private lemma complex_dotProduct_re_cauchy_schwarz {d : ℕ} (x y : Fin d → ℂ) :
    (star x ⬝ᵥ y).re ≤
      Real.sqrt ((vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) x).re) *
        Real.sqrt ((vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) y).re) := by
  have hnorm_eq : ∀ u : Fin d → ℂ,
      (vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) u).re = ∑ i : Fin d, Complex.normSq (u i) := by
    intro u
    unfold vecQuad
    rw [one_mulVec]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hnorm_eq x, hnorm_eq y]
  let Nx : ℝ := ∑ i : Fin d, Complex.normSq (x i)
  let Ny : ℝ := ∑ i : Fin d, Complex.normSq (y i)
  change (star x ⬝ᵥ y).re ≤ Real.sqrt Nx * Real.sqrt Ny
  have hNx_nn : 0 ≤ Nx := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (x i)
  have hNy_nn : 0 ≤ Ny := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (y i)
  have hcoord : ∀ i : Fin d,
      (star (x i) * y i).re ≤ Real.sqrt (Complex.normSq (x i) * Complex.normSq (y i)) := by
    intro i
    have hsq : ((star (x i) * y i).re) ^ 2 ≤
        Complex.normSq (x i) * Complex.normSq (y i) := by
      simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]
      nlinarith [sq_nonneg ((x i).re * (y i).im - (x i).im * (y i).re)]
    exact le_of_abs_le (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq)
  by_cases hNx0 : Nx = 0
  · have hx0 : ∀ i : Fin d, Complex.normSq (x i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (x j))).mp
        hNx0 i (Finset.mem_univ i)
    rw [hNx0, Real.sqrt_zero, zero_mul]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    have hi := hcoord i
    rw [hx0 i, zero_mul, Real.sqrt_zero] at hi
    exact hi
  · by_cases hNy0 : Ny = 0
    · have hy0 : ∀ i : Fin d, Complex.normSq (y i) = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (y j))).mp
          hNy0 i (Finset.mem_univ i)
      rw [hNy0, Real.sqrt_zero, mul_zero]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_nonpos fun i _ => ?_
      have hi := hcoord i
      rw [hy0 i, mul_zero, Real.sqrt_zero] at hi
      exact hi
    · have hNx_pos : 0 < Nx := lt_of_le_of_ne hNx_nn (Ne.symm hNx0)
      have hNy_pos : 0 < Ny := lt_of_le_of_ne hNy_nn (Ne.symm hNy0)
      have hsx_pos : 0 < Real.sqrt Nx := Real.sqrt_pos.mpr hNx_pos
      have hsy_pos : 0 < Real.sqrt Ny := Real.sqrt_pos.mpr hNy_pos
      have hpoint : ∀ i : Fin d,
          (star (x i) * y i).re / (Real.sqrt Nx * Real.sqrt Ny) ≤
            (1 / 2) * (Complex.normSq (x i) / Nx) +
              (1 / 2) * (Complex.normSq (y i) / Ny) := by
        intro i
        have h1 : (star (x i) * y i).re / (Real.sqrt Nx * Real.sqrt Ny) ≤
            Real.sqrt ((Complex.normSq (x i) / Nx) * (Complex.normSq (y i) / Ny)) := by
          have hc := div_le_div_of_nonneg_right (hcoord i)
            (le_of_lt (mul_pos hsx_pos hsy_pos))
          have hden : Real.sqrt Nx * Real.sqrt Ny = Real.sqrt (Nx * Ny) :=
            (Real.sqrt_mul hNx_nn Ny).symm
          have hdiv_eq :
              Real.sqrt (Complex.normSq (x i) * Complex.normSq (y i)) /
                (Real.sqrt Nx * Real.sqrt Ny) =
              Real.sqrt ((Complex.normSq (x i) / Nx) * (Complex.normSq (y i) / Ny)) := by
            rw [hden, ← Real.sqrt_div (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
            congr 1
            field_simp [ne_of_gt hNx_pos, ne_of_gt hNy_pos]
          rwa [hdiv_eq] at hc
        let u_i : ℝ := Real.sqrt (Complex.normSq (x i) / Nx)
        let v_i : ℝ := Real.sqrt (Complex.normSq (y i) / Ny)
        have h2 : Real.sqrt ((Complex.normSq (x i) / Nx) * (Complex.normSq (y i) / Ny)) =
            u_i * v_i :=
          Real.sqrt_mul (div_nonneg (Complex.normSq_nonneg _) hNx_nn) _
        have hu2 : u_i ^ 2 = Complex.normSq (x i) / Nx :=
          Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) hNx_nn)
        have hv2 : v_i ^ 2 = Complex.normSq (y i) / Ny :=
          Real.sq_sqrt (div_nonneg (Complex.normSq_nonneg _) hNy_nn)
        have hamgm : u_i * v_i ≤ (1 / 2) * u_i ^ 2 + (1 / 2) * v_i ^ 2 := by
          nlinarith [sq_nonneg (u_i - v_i)]
        linarith
      have hsum_le1 : (star x ⬝ᵥ y).re / (Real.sqrt Nx * Real.sqrt Ny) ≤ 1 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        rw [Finset.sum_div]
        calc
          ∑ i : Fin d, (star (x i) * y i).re / (Real.sqrt Nx * Real.sqrt Ny)
              ≤ ∑ i : Fin d, ((1 / 2) * (Complex.normSq (x i) / Nx) +
                  (1 / 2) * (Complex.normSq (y i) / Ny)) :=
                Finset.sum_le_sum fun i _ => hpoint i
          _ = (1 / 2) * (Nx / Nx) + (1 / 2) * (Ny / Ny) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
                rfl
          _ = 1 := by
                rw [div_self (ne_of_gt hNx_pos), div_self (ne_of_gt hNy_pos)]
                norm_num
      have hres := (div_le_iff₀ (mul_pos hsx_pos hsy_pos)).mp hsum_le1
      rwa [one_mul] at hres

/-- Kubo–Ando operator geometric mean `P #_{1/2} Q = P^{1/2} (P^{-1/2} Q P^{-1/2})^{1/2} P^{1/2}`
    (the canonical depth-1 midpoint node of every matrix circle tree). -/
def kuboAndoGeomMean {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  matPosRpow P (1 / 2) *
    matPosRpow (matPosRpow P (-(1 / 2)) * Q * matPosRpow P (-(1 / 2))) (1 / 2) *
    matPosRpow P (1 / 2)

lemma isPD_kuboAndoGeomMean {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsPD P) (hQ : IsPD Q) :
    IsPD (kuboAndoGeomMean P Q) := by
  have hinner_pd : IsPD (matPosRpow P (-(1 / 2)) * Q * matPosRpow P (-(1 / 2))) :=
    isPD_conj_hermitian_inv (isHermitian_matPosRpow P (-(1 / 2)))
      (self_mul_matPosRpow_neg hP (1 / 2)) hQ
  exact isPD_conj_hermitian_inv (isHermitian_matPosRpow P (1 / 2))
    (matPosRpow_neg_mul_self hP (1 / 2)) (isPD_matPosRpow hinner_pd (1 / 2))

private lemma mat_smul_mul_three {d : ℕ} (c₁ c₂ c₃ : ℂ)
    (A B C : Matrix (Fin d) (Fin d) ℂ) :
    (c₁ • A) * (c₂ • B) * (c₃ • C) = (c₁ * c₂ * c₃) • (A * B * C) := by
  have h12 : (c₁ • A) * (c₂ • B) = (c₁ * c₂) • (A * B) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h12, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Instantiation of `kuboAndoGeomMean` as a noncommutative `CircleTreeMatrixFunctional (1 / 2) 1`. -/
def kuboAndoCircleTreeFunctional : CircleTreeMatrixFunctional (1 / 2) 1 where
  hs_pos := by norm_num
  hs_lt_one := by norm_num
  hh_pos := by norm_num
  hh_le_one := by norm_num
  eval := kuboAndoGeomMean
  eval_psd := fun hP hQ => (isPD_kuboAndoGeomMean hP hQ).isPSD
  unitary_covariant := by
    intro d P Q W hP hQ hWW hWhW
    unfold kuboAndoGeomMean
    have hP_half := matPosRpow_unitary_conj hP.1 hWW hWhW (1 / 2)
    have hP_mhalf := matPosRpow_unitary_conj hP.1 hWW hWhW (-(1 / 2))
    rw [hP_half, hP_mhalf]
    have hmid : (W * matPosRpow P (-(1 / 2)) * Wᴴ) * (W * Q * Wᴴ) *
        (W * matPosRpow P (-(1 / 2)) * Wᴴ) =
        W * (matPosRpow P (-(1 / 2)) * Q * matPosRpow P (-(1 / 2))) * Wᴴ := by
      calc
        (W * matPosRpow P (-(1 / 2)) * Wᴴ) * (W * Q * Wᴴ) *
            (W * matPosRpow P (-(1 / 2)) * Wᴴ)
            = W * (matPosRpow P (-(1 / 2)) * (Wᴴ * W) * Q * (Wᴴ * W) *
                matPosRpow P (-(1 / 2))) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * (matPosRpow P (-(1 / 2)) * Q * matPosRpow P (-(1 / 2))) * Wᴴ := by
              rw [hWhW, Matrix.mul_one, Matrix.mul_one]
    have hmid_H : (matPosRpow P (-(1 / 2)) * Q * matPosRpow P (-(1 / 2))).IsHermitian :=
      (isPD_conj_hermitian_inv (isHermitian_matPosRpow P (-(1 / 2)))
        (self_mul_matPosRpow_neg hP (1 / 2)) hQ).1
    rw [hmid, matPosRpow_unitary_conj hmid_H hWW hWhW (1 / 2)]
    let S := matPosRpow P (1 / 2)
    let R := matPosRpow (matPosRpow P (-(1 / 2)) * Q * matPosRpow P (-(1 / 2))) (1 / 2)
    calc
      (W * S * Wᴴ) * (W * R * Wᴴ) * (W * S * Wᴴ)
          = W * (S * (Wᴴ * W) * R * (Wᴴ * W) * S) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (S * R * S) * Wᴴ := by rw [hWhW, Matrix.mul_one, Matrix.mul_one]
  directSum_map := by
    intro d₁ d₂ P₁ Q₁ P₂ Q₂ hP₁ hQ₁ hP₂ hQ₂
    unfold kuboAndoGeomMean
    rw [matPosRpow_matDirectSum hP₁.1 hP₂.1 (1 / 2),
        matPosRpow_matDirectSum hP₁.1 hP₂.1 (-(1 / 2)),
        matDirectSum_mul, matDirectSum_mul]
    have hH₁ : (matPosRpow P₁ (-(1 / 2)) * Q₁ * matPosRpow P₁ (-(1 / 2))).IsHermitian :=
      (isPD_conj_hermitian_inv (isHermitian_matPosRpow P₁ (-(1 / 2)))
        (self_mul_matPosRpow_neg hP₁ (1 / 2)) hQ₁).1
    have hH₂ : (matPosRpow P₂ (-(1 / 2)) * Q₂ * matPosRpow P₂ (-(1 / 2))).IsHermitian :=
      (isPD_conj_hermitian_inv (isHermitian_matPosRpow P₂ (-(1 / 2)))
        (self_mul_matPosRpow_neg hP₂ (1 / 2)) hQ₂).1
    rw [matPosRpow_matDirectSum hH₁ hH₂ (1 / 2), matDirectSum_mul, matDirectSum_mul]
  tensor_map := by
    intro d₁ d₂ P₁ Q₁ P₂ Q₂ hP₁ hQ₁ hP₂ hQ₂
    unfold kuboAndoGeomMean
    rw [matPosRpow_matTensor hP₁.isPSD hP₂.isPSD (1 / 2),
        matPosRpow_matTensor hP₁.isPSD hP₂.isPSD (-(1 / 2)),
        matTensor_mul, matTensor_mul]
    have hPSD₁ : IsPSD (matPosRpow P₁ (-(1 / 2)) * Q₁ * matPosRpow P₁ (-(1 / 2))) :=
      (isPD_conj_hermitian_inv (isHermitian_matPosRpow P₁ (-(1 / 2)))
        (self_mul_matPosRpow_neg hP₁ (1 / 2)) hQ₁).isPSD
    have hPSD₂ : IsPSD (matPosRpow P₂ (-(1 / 2)) * Q₂ * matPosRpow P₂ (-(1 / 2))) :=
      (isPD_conj_hermitian_inv (isHermitian_matPosRpow P₂ (-(1 / 2)))
        (self_mul_matPosRpow_neg hP₂ (1 / 2)) hQ₂).isPSD
    rw [matPosRpow_matTensor hPSD₁ hPSD₂ (1 / 2), matTensor_mul, matTensor_mul]
  homog_pos := by
    intro d P Q a b hP hQ ha hb
    unfold kuboAndoGeomMean
    have h1 : (1 : ℝ) * (1 / 2) = 1 / 2 := by ring
    have h2 : (1 : ℝ) * (1 - 1 / 2) = 1 / 2 := by ring
    rw [h1, h2]
    rw [matPosRpow_smul_pos hP.1 ha (1 / 2),
        matPosRpow_smul_pos hP.1 ha (-(1 / 2))]
    have hH_mid : (matPosRpow P (-(1 / 2)) * Q * matPosRpow P (-(1 / 2))).IsHermitian :=
      (isPD_conj_hermitian_inv (isHermitian_matPosRpow P (-(1 / 2)))
        (self_mul_matPosRpow_neg hP (1 / 2)) hQ).1
    have hmid_smul :
        (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • matPosRpow P (-(1 / 2))) * ((b : ℂ) • Q) *
          (((a ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • matPosRpow P (-(1 / 2))) =
        (((a ^ (-(1 / 2 : ℝ)) * b * a ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) •
          (matPosRpow P (-(1 / 2)) * Q * matPosRpow P (-(1 / 2))) := by
      rw [mat_smul_mul_three]
      simp only [← Complex.ofReal_mul]
    have hcoef_pos : 0 < a ^ (-(1 / 2 : ℝ)) * b * a ^ (-(1 / 2 : ℝ)) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos ha _) hb) (Real.rpow_pos_of_pos ha _)
    rw [hmid_smul, matPosRpow_smul_pos hH_mid hcoef_pos (1 / 2), mat_smul_mul_three]
    simp only [← Complex.ofReal_mul]
    congr 1
    have hscalar :
        (a ^ (1 / 2 : ℝ)) *
          ((a ^ (-(1 / 2 : ℝ)) * b * a ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ)) *
          (a ^ (1 / 2 : ℝ)) =
        a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
      have ha_comb : a ^ (-(1 / 2 : ℝ)) * b * a ^ (-(1 / 2 : ℝ)) = a ^ (-1 : ℝ) * b := by
        calc
          a ^ (-(1 / 2 : ℝ)) * b * a ^ (-(1 / 2 : ℝ))
              = (a ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ))) * b := by ring
          _ = a ^ (-1 : ℝ) * b := by
                rw [← Real.rpow_add ha]; norm_num
      rw [ha_comb,
          Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos ha _)) (le_of_lt hb),
          ← Real.rpow_mul (le_of_lt ha)]
      have hexp : (-1 : ℝ) * (1 / 2) = -(1 / 2) := by ring
      rw [hexp]
      calc
        a ^ (1 / 2 : ℝ) * (a ^ (-(1 / 2 : ℝ)) * b ^ (1 / 2 : ℝ)) * a ^ (1 / 2 : ℝ)
            = (a ^ (1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ))) * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
              ring
        _ = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
    exact congrArg Complex.ofReal hscalar
  unit_vec_bound := by
    intro d P Q hP hQ v _
    unfold kuboAndoGeomMean
    have h1 : (1 : ℝ) * (1 / 2) = 1 / 2 := by ring
    have h2 : (1 : ℝ) * (1 - 1 / 2) = 1 / 2 := by ring
    rw [h1, h2]
    let S := matPosRpow P (1 / 2)
    let S_inv := matPosRpow P (-(1 / 2))
    let M_in := S_inv * Q * S_inv
    let R := matPosRpow M_in (1 / 2)
    have hSH : Sᴴ = S := isHermitian_matPosRpow P (1 / 2)
    have hSinvH : S_invᴴ = S_inv := isHermitian_matPosRpow P (-(1 / 2))
    have hRH : Rᴴ = R := isHermitian_matPosRpow M_in (1 / 2)
    have hS2 : S * S = P := matPosRpow_half_sq_of_isPSD hP.isPSD
    have hMin_psd : IsPSD M_in :=
      (isPD_conj_hermitian_inv (isHermitian_matPosRpow P (-(1 / 2)))
        (self_mul_matPosRpow_neg hP (1 / 2)) hQ).isPSD
    have hR2 : R * R = M_in := matPosRpow_half_sq_of_isPSD hMin_psd
    have hSinv_S : S_inv * S = 1 := matPosRpow_neg_mul_self hP (1 / 2)
    let x : Fin d → ℂ := S *ᵥ v
    let y : Fin d → ℂ := R *ᵥ x
    have hlhs : (vecQuad (S * R * S) v).re = (star x ⬝ᵥ y).re := by
      have hSRS : S * R * S = S * R * Sᴴ := by rw [hSH]
      rw [hSRS, vecQuad_conj S R v, hSH]
      rfl
    have hnorm_x : (vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) x).re = (vecQuad P v).re := by
      have hc := vecQuad_conj S (1 : Matrix (Fin d) (Fin d) ℂ) v
      rw [hSH, Matrix.mul_one, hS2] at hc
      exact congrArg Complex.re hc.symm
    have hnorm_y : (vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) y).re = (vecQuad Q v).re := by
      have hc1 := vecQuad_conj R (1 : Matrix (Fin d) (Fin d) ℂ) x
      rw [hRH, Matrix.mul_one, hR2] at hc1
      have hc2 := vecQuad_conj S M_in v
      have hrec_Q : S * M_in * S = Q := by
        dsimp only [M_in]
        calc
          S * (S_inv * Q * S_inv) * S = (S * S_inv) * Q * (S_inv * S) := by
            simp only [Matrix.mul_assoc]
          _ = Q := by
            rw [self_mul_matPosRpow_neg hP (1 / 2), hSinv_S, Matrix.one_mul, Matrix.mul_one]
      rw [hSH, hrec_Q] at hc2
      exact congrArg Complex.re (hc1.symm.trans hc2.symm)
    rw [hlhs, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← hnorm_x, ← hnorm_y]
    exact complex_dotProduct_re_cauchy_schwarz x y

/-- **Pillar II Concrete Witness 1a (`witness_kubo_ando_geom_mean_petz_bound`)**:
    Instantiating `master_universal_petz_upper_bound` with `kuboAndoCircleTreeFunctional` yields
    the Ando–Hiai / Petz–Hasegawa trace inequality between the noncommutative Kubo–Ando operator
    geometric mean and the Petz affinity at `s = 1 / 2`:
    `Re Tr(P #_{1/2} Q) ≤ Re Tr(P^{1/2} * Q^{1/2})` for all `P, Q ≻ 0`! -/
theorem witness_kubo_ando_geom_mean_petz_bound {d : ℕ}
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsPD P) (hQ : IsPD Q) :
    (Matrix.trace (kuboAndoGeomMean P Q)).re ≤
      (Matrix.trace (matPosRpow P (1 / 2) * matPosRpow Q (1 / 2))).re := by
  have hub := master_universal_petz_upper_bound kuboAndoCircleTreeFunctional hP hQ
  unfold petzFunctional kuboAndoCircleTreeFunctional at hub
  have h1 : (1 : ℝ) / 1 = 1 := by norm_num
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, matPosRpow_one_of_isPSD (isPD_kuboAndoGeomMean hP hQ).isPSD, h2] at hub
  exact hub

/-- **Pillar II Concrete Witness 1b (`witness_kubo_ando_petz_bound_sharp_self`)**:
    Non-vacuity and sharpness of Theorem D-2: for every `d > 0` and every `P ≻ 0`,
    `kuboAndoGeomMean P P = P`, so `Φ_#(P, P) = Re Tr(P^{1/2} * P^{1/2}) = Re Tr(P) > 0`,
    attaining exact equality in `master_universal_petz_upper_bound`! -/
theorem witness_kubo_ando_petz_bound_sharp_self {d : ℕ} (hd : 0 < d)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsPD P) :
    kuboAndoGeomMean P P = P ∧
    petzFunctional kuboAndoCircleTreeFunctional P P =
      (Matrix.trace (matPosRpow P (1 / 2) * matPosRpow P (1 - 1 / 2))).re ∧
    0 < petzFunctional kuboAndoCircleTreeFunctional P P := by
  have hself : kuboAndoGeomMean P P = P := by
    unfold kuboAndoGeomMean
    have hmid : matPosRpow P (-(1 / 2)) * P * matPosRpow P (-(1 / 2)) = 1 := by
      have hP_sq : P = matPosRpow P (1 / 2) * matPosRpow P (1 / 2) :=
        (matPosRpow_half_sq_of_isPSD hP.isPSD).symm
      calc
        matPosRpow P (-(1 / 2)) * P * matPosRpow P (-(1 / 2))
            = matPosRpow P (-(1 / 2)) *
                (matPosRpow P (1 / 2) * matPosRpow P (1 / 2)) *
                matPosRpow P (-(1 / 2)) := by
              conv_lhs => arg 1; arg 2; rw [hP_sq]
        _ = (matPosRpow P (-(1 / 2)) * matPosRpow P (1 / 2)) *
              (matPosRpow P (1 / 2) * matPosRpow P (-(1 / 2))) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [matPosRpow_neg_mul_self hP (1 / 2), self_mul_matPosRpow_neg hP (1 / 2),
                  Matrix.mul_one]
    rw [hmid, matPosRpow_one_mat d (1 / 2), Matrix.mul_one, matPosRpow_half_sq_of_isPSD hP.isPSD]
  have hΦ_eq : petzFunctional kuboAndoCircleTreeFunctional P P = (Matrix.trace P).re := by
    unfold petzFunctional kuboAndoCircleTreeFunctional
    dsimp only
    rw [hself, show (1 : ℝ) / 1 = 1 by norm_num, matPosRpow_one_of_isPSD hP.isPSD]
  have hR_eq : (Matrix.trace (matPosRpow P (1 / 2) * matPosRpow P (1 - 1 / 2))).re =
      (Matrix.trace P).re := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, matPosRpow_half_sq_of_isPSD hP.isPSD]
  have htr_pos : 0 < (Matrix.trace P).re := by
    have h := (trace_mul_isPD_pos_and_im_zero hd hP (isPD_one d)).1
    rwa [Matrix.mul_one] at h
  exact ⟨hself, hΦ_eq.trans hR_eq.symm, hΦ_eq.symm ▸ htr_pos⟩

/-! ### 3B. Lieb–Petz Quasi-Relative Entropy Data-Processing Inequality via Theorem F -/

/-- Binary weight vector `![s, 1 - s] : Fin 2 → ℝ` for the Petz affinity experiment functional. -/
def petzBinaryWeights (s : ℝ) : Fin 2 → ℝ := ![s, 1 - s]

/-- Standard Petz affinity `F_s(X) = Re Tr(X_0^s * X_1^{1 - s})` (`0 < s < 1`) packaged as a
    two-hypothesis `ExperimentFunctional 2 (petzBinaryWeights s)`. -/
def petzAffinityExperimentFunctional {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1) :
    ExperimentFunctional 2 (petzBinaryWeights s) where
  hw_nonneg := fun i => by
    fin_cases i
    · dsimp [petzBinaryWeights]; linarith
    · dsimp [petzBinaryWeights]; linarith
  hw_sum := by
    rw [Fin.sum_univ_two]
    dsimp [petzBinaryWeights]
    ring
  eval := fun {_d} _hd X => (Matrix.trace (matPosRpow (X 0) s * matPosRpow (X 1) (1 - s))).re
  eval_nonneg := fun {_d} hd {_X} hX =>
    le_of_lt (trace_mul_isPD_pos_and_im_zero hd
      (isPD_matPosRpow (hX 0) s) (isPD_matPosRpow (hX 1) (1 - s))).1
  unitary_invariant := by
    intro d _hd X hX U hUUh hUhU
    dsimp only
    rw [matPosRpow_unitary_conj (hX 0).1 hUUh hUhU s,
        matPosRpow_unitary_conj (hX 1).1 hUUh hUhU (1 - s)]
    have htr :
        Matrix.trace ((U * matPosRpow (X 0) s * Uᴴ) * (U * matPosRpow (X 1) (1 - s) * Uᴴ)) =
        Matrix.trace (matPosRpow (X 0) s * matPosRpow (X 1) (1 - s)) := by
      calc
        Matrix.trace ((U * matPosRpow (X 0) s * Uᴴ) * (U * matPosRpow (X 1) (1 - s) * Uᴴ))
            = Matrix.trace (U * (matPosRpow (X 0) s * (Uᴴ * U) * matPosRpow (X 1) (1 - s)) * Uᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (matPosRpow (X 0) s * matPosRpow (X 1) (1 - s)) := by
              rw [hUhU, Matrix.mul_one, Matrix.trace_mul_cycle U _ (Uᴴ), hUhU, Matrix.one_mul]
    rw [htr]
  directSum_add := by
    intro d₁ d₂ _hd₁ _hd₂ X₁ X₂ hX₁ hX₂
    dsimp only
    rw [matPosRpow_matDirectSum (hX₁ 0).1 (hX₂ 0).1 s,
        matPosRpow_matDirectSum (hX₁ 1).1 (hX₂ 1).1 (1 - s),
        matDirectSum_mul, matDirectSum_trace, Complex.add_re]
  tensor_mul := by
    intro d₁ d₂ hd₁ hd₂ X₁ X₂ hX₁ hX₂
    dsimp only [expTensor]
    rw [matPosRpow_matTensor (hX₁ 0).isPSD (hX₂ 0).isPSD s,
        matPosRpow_matTensor (hX₁ 1).isPSD (hX₂ 1).isPSD (1 - s),
        matTensor_mul, matTensor_trace]
    have him₁ := (trace_mul_isPD_pos_and_im_zero hd₁
      (isPD_matPosRpow (hX₁ 0) s) (isPD_matPosRpow (hX₁ 1) (1 - s))).2
    have him₂ := (trace_mul_isPD_pos_and_im_zero hd₂
      (isPD_matPosRpow (hX₂ 0) s) (isPD_matPosRpow (hX₂ 1) (1 - s))).2
    rw [Complex.mul_re, him₁, him₂, mul_zero, sub_zero]
  homog_pos := by
    intro d _hd X hX c hc
    dsimp only
    rw [Fin.prod_univ_two]
    have hw0 : petzBinaryWeights s 0 = s := rfl
    have hw1 : petzBinaryWeights s 1 = 1 - s := rfl
    rw [hw0, hw1,
        matPosRpow_smul_pos (hX 0).1 (hc 0) s,
        matPosRpow_smul_pos (hX 1).1 (hc 1) (1 - s),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]

/-- Slotwise Loewner monotonicity of `petzAffinityExperimentFunctional` via Loewner–Heinz! -/
lemma isSlotwiseLoewnerMonotone_petzAffinity {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1) :
    IsSlotwiseLoewnerMonotone (petzAffinityExperimentFunctional hs_pos hs_lt) := by
  intro d _hd X X' hX hX' hle
  dsimp only [petzAffinityExperimentFunctional]
  have hq_pos : 0 < 1 - s := sub_pos.mpr hs_lt
  have hs_le1 : s ≤ 1 := le_of_lt hs_lt
  have hq_le1 : 1 - s ≤ 1 := by linarith
  have h0_mono : matPosRpow (X 0) s ≼ₗ matPosRpow (X' 0) s :=
    loewner_matPosRpow_mono_psd (hX 0).isPSD (hX' 0).isPSD (hle 0) hs_pos hs_le1
  have h1_mono : matPosRpow (X 1) (1 - s) ≼ₗ matPosRpow (X' 1) (1 - s) :=
    loewner_matPosRpow_mono_psd (hX 1).isPSD (hX' 1).isPSD (hle 1) hq_pos hq_le1
  calc
    (Matrix.trace (matPosRpow (X 0) s * matPosRpow (X 1) (1 - s))).re
        ≤ (Matrix.trace (matPosRpow (X 0) s * matPosRpow (X' 1) (1 - s))).re :=
          trace_mul_re_le_of_loewner (isPSD_matPosRpow (X 0) s) h1_mono
    _ = (Matrix.trace (matPosRpow (X' 1) (1 - s) * matPosRpow (X 0) s)).re := by
          rw [Matrix.trace_mul_comm]
    _ ≤ (Matrix.trace (matPosRpow (X' 1) (1 - s) * matPosRpow (X' 0) s)).re :=
          trace_mul_re_le_of_loewner (isPSD_matPosRpow (X' 1) (1 - s)) h0_mono
    _ = (Matrix.trace (matPosRpow (X' 0) s * matPosRpow (X' 1) (1 - s))).re := by
          rw [Matrix.trace_mul_comm]

/-- **Pillar II Landmark Application Witness (`witness_lieb_petz_affinity_cptp_data_processing`)**:
    Combining Loewner–Heinz operator monotonicity (`0 < s < 1`) with Master Theorem F
    (`master_slotwise_loewner_iff_cptp_data_processing`) yields a pure operator-domination and
    symmetric-compression proof of the Lieb–Petz quasi-relative entropy data-processing inequality:
    for ANY channel `Φ : CPTPMap d₁ d₂` (`0 < d₁, d₂`) mapping positive definite `P, Q ∈ M_{d₁}(ℂ)`
    to positive definite `Φ(P), Φ(Q) ∈ M_{d₂}(ℂ)` and ANY `0 < s < 1`,
    `Re Tr(P^s * Q^{1 - s}) ≤ Re Tr(Φ(P)^s * Φ(Q)^{1 - s})`! -/
theorem witness_lieb_petz_affinity_cptp_data_processing
    {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1)
    {P Q : Matrix (Fin d₁) (Fin d₁) ℂ} (hP : IsPD P) (hQ : IsPD Q)
    (Φ : CPTPMap d₁ d₂)
    (hΦP : IsPD (Φ.apply P)) (hΦQ : IsPD (Φ.apply Q)) :
    (Matrix.trace (matPosRpow P s * matPosRpow Q (1 - s))).re ≤
      (Matrix.trace (matPosRpow (Φ.apply P) s * matPosRpow (Φ.apply Q) (1 - s))).re := by
  let F := petzAffinityExperimentFunctional hs_pos hs_lt
  have hdpi : IsCPTPDataProcessingMonotone F :=
    (master_slotwise_loewner_iff_cptp_data_processing F).mp
      (isSlotwiseLoewnerMonotone_petzAffinity hs_pos hs_lt)
  let X : Experiment 2 d₁ := fun i => if i = 0 then P else Q
  have hX_pd : IsPDExperiment X := fun i => by
    dsimp only [X]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact hP
    · simp only [hi, ↓reduceIte]; exact hQ
  have hΦX_pd : IsPDExperiment (fun i => Φ.apply (X i)) := fun i => by
    dsimp only [X]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact hΦP
    · simp only [hi, ↓reduceIte]; exact hΦQ
  exact hdpi hd₁ hd₂ hX_pd Φ hΦX_pd

end CatalystCenterPetz
