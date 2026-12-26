module

public import ZeroInterDuality.Basic
public import ZeroInterDuality.SpectralCalculus
public import ZeroInterDuality.SymmetricCompression
public import ZeroInterDuality.JointExponentFidelityDuality
public import ZeroInterDuality.ZeroInterRateAndCyclicCatalyst
public import ZeroInterDuality.ContactOrderDimensionLaw

/-!
# Asymptotic and Catalytic Conversion of Binary Quantum Statistical Experiments: Master Theorems

This top-level clean-room module aggregates and exports the three foundational pillars of the
large-sample and catalytic conversion theory for finite-dimensional quantum statistical experiments:

* **Pillar I (`JointExponentFidelityDuality`)**:
  1. `pillar1_finite_block_spectral_overlap_sandwiches`: Finite-block joint-exponent fidelity and
     two-parameter spectral log-moment eigenbasis overlap sandwiches (`O((log D_n)/n)` error),
     both on general `D`-dimensional density matrix pairs and on `n`-fold tensor powers compressed
     to the polynomial-dimension symmetric subspace (`D_n ≤ (n + 1)^{d²}`).
  2. `pillar1_legendre_fenchel_duality_and_zero_intersection`: Uniform convergence `U_{X, n} → U_X`
     on `[0, ∞)²`, continuity, joint convexity, coordinatewise antitonicity, and `1`-Lipschitz
     regularity of `U_X`, joint concavity, tensor additivity, and common-channel `CPTPMap`
     monotonicity of `g_X`, exact two-way Legendre–Fenchel spectral duality with attainment,
     boundary identities `U_X(0, 0) = g_X(1, 1) = -2 log F(A, B)` and global lower bound
     `U_X(x, y) ≥ g_X(0, 0) = -2 log ‖Π_A Π_B‖_op`, and the support zero-intersection criterion
     `range(Π_A) ∩ range(Π_B) = {0} ↔ ‖Π_A Π_B‖_op < 1 ↔ -2 log ‖Π_A Π_B‖_op > 0`.

* **Pillar II (`ZeroInterRateAndCyclicCatalyst`)**:
  1. `pillar2_catalytic_cancellation_and_universal_rate_upper_bound`: Pointwise cancellation of
     any finite-dimensional pairwise non-orthogonal catalyst `C` in two-parameter spectral
     log-moments, finite-block catalytic rate bound `m / n ≤ R_*(X, Y)`, universal asymptotic rate
     hierarchy `0 ≤ R(X, Y) ≤ R_cat(X, Y) ≤ R_*(X, Y)`, and strict reverse-ordering obstruction.
  2. `pillar2_zero_intersection_strict_joint_exponent_slack_transfer`: Uniform strict joint-exponent
     potential slack transfer `U_X(x, y) ≥ r U_Y(x / r, y / r) + (1 - r / R_*) g_X(0, 0)` across
     the entire nonnegative quadrant `x, y ≥ 0` for every strictly suboptimal rate `0 < r < R_*`
     whenever `X` has zero support intersection.
  3. `pillar2_universal_cyclic_shift_physical_catalyst_cptp`: Universal `N`-block-to-single-copy
     cyclic-shift physical catalyst construction on true finite-Kraus complex-matrix `CPTPMap`
     channels for **arbitrary** number of hypotheses `h`, **arbitrary** dimensions `d₁, d₂`,
     **arbitrary** pairwise non-orthogonal experiments `X, Y`, and **arbitrary** block length
     `N ≥ 1`, proving `IsValidExperiment T`, `IsPairwiseNonOrthogonal T`,
     `CatalyticConvertibleWith X Y T`, and `CatalyticConvertible X Y` on the exact direct-sum
     dimension `∑_{j = 0}^{N - 1} d₁^{N - 1 - j} d₂^j`.

* **Pillar III (`ContactOrderDimensionLaw`)**:
  1. `pillar3_contact_order_minimum_transmission_dimension_law`: Universal `1`-Lipschitz edge
     penalty bound `0 ≤ E_r(a, z) ≤ ‖a - z‖₁`, central-ball multiscale packing lower bound
     `|𝒜| ≥ c_low ε^{-2 + 2/p}`, dyadic-annuli merged-axis grid covering upper bound
     `|𝒢₁|, |𝒢₂| ≤ C_D ε^{-1 + 1/p}`, and tight two-sided asymptotic laws
     `D(ε) = Θ(ε^{-1 + 1/p})` and `K_d(ε) = Θ(max{1, ε^{-2 + 2/p} / d²})` (with `d`-independent
     constants for all `d ≥ 2`) for any interior contact order `p ≥ 2`.
  2. `pillar3_even_contact_order_quantum_realization`: Exact nonnegative binomial splitting
     `(A - 1)^{2 m} + (B - 1)^{2 m} = D_+(A, B) - D_-(A, B) = P_Y(A, B) - P_X(A, B)` and explicit
     finite-dimensional zero-intersection quantum experiment pair `(X^{(2 m)}, Y^{(2 m)})` for
     **every** positive integer `m ≥ 1` (even contact order `p = 2 m`), achieving `R_* = 1`,
     global ordering `g_X ≥ g_Y` on `[0, 1]²` with equality **uniquely** at `w₀ = (1/2, 1/2)`,
     and two-sided isotropic `2 m`-th order contact `c_m ‖w - w₀‖₂^{2 m} ≤ g_X(w) - g_Y(w) ≤
     C_m ‖w - w₀‖₂^{2 m}` near `w₀`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ZeroInterDuality

open Matrix BigOperators

/-! ## Pillar I: Joint-Exponent Quantum Fidelity and Complete Two-Parameter Legendre–Fenchel Duality -/

/-- **Pillar I.1 — Finite-Block Joint-Exponent and Spectral Log-Moment Overlap Sandwiches**:
    Combines the general `D`-dimensional density-matrix spectral overlap sandwich
    (`exists_spectralOverlapData_and_sandwiches`) with the polynomial-dimension (`D_n ≤ (n + 1)^{d²}`)
    symmetric-subspace compressed `n`-block sandwich (`experiment_compressed_spectral_sandwiches`). -/
theorem pillar1_finite_block_spectral_overlap_sandwiches :
    (∀ {D n : ℕ}, 1 ≤ n → ∀ {A B : Matrix (Fin D) (Fin D) ℂ},
      IsDensityMatrix A → IsDensityMatrix B → 0 < (Matrix.trace (A * B)).re →
      ∃ S : SpectralOverlapData D n A B,
        (∀ x y : ℝ,
          S.discreteEnvelope x y - 4 * Real.log (D : ℝ) / (n : ℝ) ≤
            blockJointExponentPotential n A B x y ∧
          blockJointExponentPotential n A B x y ≤ S.discreteEnvelope x y) ∧
        (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
          0 ≤ S.discreteMomentMin u v - (1 / (n : ℝ)) * pairLogMoment A B u v ∧
          S.discreteMomentMin u v - (1 / (n : ℝ)) * pairLogMoment A B u v ≤
            4 * Real.log (D : ℝ) / (n : ℝ))) ∧
    (∀ {d : ℕ} {X : Experiment 2 d},
      IsValidExperiment X → IsPairwiseNonOrthogonal X →
      ∀ {n : ℕ}, 1 ≤ n →
      ∃ (D_n : ℕ) (A_n B_n : Matrix (Fin D_n) (Fin D_n) ℂ)
        (S : SpectralOverlapData D_n n A_n B_n),
        1 ≤ D_n ∧ D_n ≤ (n + 1) ^ (d ^ 2) ∧
        IsDensityMatrix A_n ∧ IsDensityMatrix B_n ∧
        (∀ x y : ℝ,
          S.discreteEnvelope x y - 4 * Real.log (D_n : ℝ) / (n : ℝ) ≤
            finiteJointExponentPotential X n x y ∧
          finiteJointExponentPotential X n x y ≤ S.discreteEnvelope x y) ∧
        (∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
          0 ≤ S.discreteMomentMin u v - spectralLogMoment X u v ∧
          S.discreteMomentMin u v - spectralLogMoment X u v ≤
            4 * Real.log (D_n : ℝ) / (n : ℝ))) := by
  refine ⟨?_, ?_⟩
  · intro D n hn A B hA hB hpos
    exact exists_spectralOverlapData_and_sandwiches hn hA hB hpos
  · intro d X hX hX_no n hn
    exact experiment_compressed_spectral_sandwiches hX hX_no hn

/-- **Pillar I.2 — Complete Two-Parameter Legendre–Fenchel Spectral Duality and Zero-Intersection Criterion**:
    Packages the full regularity, two-way Legendre–Fenchel conjugacy, boundary/global identities,
    tensor additivity, `CPTPMap` data-processing inequalities, and the Hilbert-space support
    zero-intersection characterization. -/
theorem pillar1_legendre_fenchel_duality_and_zero_intersection :
    -- (a) Support zero-intersection criterion for non-orthogonal orthogonal projections
    (∀ {d : ℕ} {PA PB : Matrix (Fin d) (Fin d) ℂ},
      IsOrthProj PA → IsOrthProj PB → PA * PB ≠ 0 →
      (LinearMap.range PA.toLin' ⊓ LinearMap.range PB.toLin' = ⊥ ↔ opNorm (PA * PB) < 1) ∧
      (opNorm (PA * PB) < 1 ↔ 0 < -2 * Real.log (opNorm (PA * PB)))) ∧
    -- (b) Uniform limit, regularity, two-way Legendre–Fenchel duality, and boundary/origin bounds
    (∀ {d : ℕ} {X : Experiment 2 d},
      IsValidExperiment X → IsPairwiseNonOrthogonal X →
      (∀ {ε : ℝ}, 0 < ε → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ x ≥ 0, ∀ y ≥ 0,
        |finiteJointExponentPotential X n x y - jointExponentPotential X x y| < ε) ∧
      Continuous (fun p : ℝ × ℝ => jointExponentPotential X p.1 p.2) ∧
      ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
        (fun p : ℝ × ℝ => jointExponentPotential X p.1 p.2) ∧
      (∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ ≤ x₂ → y₁ ≤ y₂ →
        jointExponentPotential X x₂ y₂ ≤ jointExponentPotential X x₁ y₁) ∧
      (∀ x₁ y₁ x₂ y₂ : ℝ,
        |jointExponentPotential X x₁ y₁ - jointExponentPotential X x₂ y₂| ≤ |x₁ - x₂| + |y₁ - y₂|) ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        (fun w : ℝ × ℝ => spectralLogMoment X w.1 w.2) ∧
      (∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        (∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
          jointExponentPotential X x y = spectralLogMoment X u v - u * x - v * y) ∧
        jointExponentPotential X x y =
          sSup { val : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
            val = spectralLogMoment X u v - u * x - v * y }) ∧
      (∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        spectralLogMoment X u v =
          sInf { val : ℝ | ∃ x ≥ 0, ∃ y ≥ 0,
            val = jointExponentPotential X x y + u * x + v * y }) ∧
      (jointExponentPotential X 0 0 = spectralLogMoment X 1 1 ∧
        spectralLogMoment X 1 1 = -2 * Real.log (rootFidelity (X 0) (X 1))) ∧
      (spectralLogMoment X 0 0 =
        -2 * Real.log (opNorm (supportProj (X 0) * supportProj (X 1))) ∧
        ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
          spectralLogMoment X 0 0 ≤ jointExponentPotential X x y)) ∧
    -- (c) Tensor additivity and common `CPTPMap` monotonicity
    (∀ {d₁ d₂ : ℕ} {X : Experiment 2 d₁} {Y : Experiment 2 d₂},
      IsValidExperiment X → IsPairwiseNonOrthogonal X →
      IsValidExperiment Y → IsPairwiseNonOrthogonal Y →
      (∀ u v : ℝ,
        spectralLogMoment (expTensor X Y) u v =
          spectralLogMoment X u v + spectralLogMoment Y u v) ∧
      (∀ (Φ : CPTPMap d₁ d₂), (∀ i : Fin 2, Φ.apply (X i) = Y i) →
        (∀ x y : ℝ, jointExponentPotential Y x y ≤ jointExponentPotential X x y) ∧
        (∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
          spectralLogMoment Y u v ≤ spectralLogMoment X u v))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d PA PB hPA hPB hne
    exact orthProj_zero_intersection_iff hPA hPB hne
  · intro d X hX hX_no
    refine ⟨?_,
      continuous_jointExponentPotential hX hX_no,
      convexOn_jointExponentPotential hX hX_no,
      ?_,
      jointExponentPotential_lipschitz hX hX_no,
      concaveOn_spectralLogMoment hX hX_no,
      ?_,
      ?_,
      jointExponentPotential_zero_zero_eq_spectralLogMoment_one_one hX hX_no,
      ⟨spectralLogMoment_zero_zero X, ?_⟩⟩
    · intro ε hε
      exact tendstoUniformlyOn_finiteJointExponentPotential hX hX_no hε
    · intro x₁ y₁ x₂ y₂ hx hy
      exact jointExponentPotential_antitone hX hX_no hx hy
    · intro x y hx hy
      exact jointExponentPotential_eq_legendre_sup_and_attained hX hX_no hx hy
    · intro u v hu0 hu1 hv0 hv1
      exact spectralLogMoment_eq_legendre_inf hX hX_no hu0 hu1 hv0 hv1
    · intro x y hx hy
      exact jointExponentPotential_ge_spectralLogMoment_zero_zero hX hX_no hx hy
  · intro d₁ d₂ X Y hX hX_no hY hY_no
    refine ⟨spectralLogMoment_expTensor hX hX_no hY hY_no, fun Φ hΦ =>
      ⟨jointExponentPotential_le_of_cptp hX hX_no hY hY_no Φ hΦ, ?_⟩⟩
    intro u v hu0 hu1 hv0 hv1
    exact spectralLogMoment_le_of_cptp hX hX_no hY hY_no Φ hΦ hu0 hu1 hv0 hv1

/-! ## Pillar II: Catalytic Cancellation, Strict Slack Transfer, and Universal Cyclic-Shift Catalyst -/

/-- **Pillar II.1 — Catalytic Spectral Cancellation and Universal Rate Upper Bound (`0 ≤ R ≤ R_cat ≤ R_*`)**. -/
theorem pillar2_catalytic_cancellation_and_universal_rate_upper_bound :
    -- (a) Pointwise finite-dimensional catalyst cancellation
    (∀ {d₁ d₂ d_c : ℕ} {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {C : Experiment 2 d_c},
      IsPairwiseNonOrthogonal X → IsPairwiseNonOrthogonal Y → IsPairwiseNonOrthogonal C →
      ∀ (n m : ℕ), CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) C →
      ∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        (m : ℝ) * spectralLogMoment Y u v ≤ (n : ℝ) * spectralLogMoment X u v) ∧
    -- (b) Finite-block catalytic conversion rate bound `m / n ≤ R_*(X, Y)`
    (∀ {d₁ d₂ d_c : ℕ} {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {C : Experiment 2 d_c},
      IsPairwiseNonOrthogonal X → IsPairwiseNonOrthogonal Y → Y 0 ≠ Y 1 →
      IsPairwiseNonOrthogonal C →
      ∀ {n m : ℕ}, 1 ≤ n → CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) C →
        (m : ℝ) / (n : ℝ) ≤ optimalSpectralRate X Y) ∧
    -- (c) Asymptotic exact & catalytic rate hierarchy `0 ≤ R(X, Y) ≤ R_cat(X, Y) ≤ R_*(X, Y)`
    (∀ {d₁ d₂ : ℕ} {X : Experiment 2 d₁} {Y : Experiment 2 d₂},
      IsPairwiseNonOrthogonal X → IsPairwiseNonOrthogonal Y → Y 0 ≠ Y 1 →
      0 ≤ asymptoticExactRate X Y ∧
      asymptoticExactRate X Y ≤ asymptoticCatalyticRate X Y ∧
      asymptoticCatalyticRate X Y ≤ optimalSpectralRate X Y) ∧
    -- (d) Single-shot catalytic & equal-block obstruction under strict reverse inequality
    (∀ {d₁ d₂ : ℕ} {X : Experiment 2 d₁} {Y : Experiment 2 d₂},
      IsPairwiseNonOrthogonal X → IsPairwiseNonOrthogonal Y →
      ∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
        spectralLogMoment X u v < spectralLogMoment Y u v →
        ¬ CatalyticConvertible X Y ∧
        ∀ N : ℕ, 1 ≤ N → ¬ ExactConvertible (expTensorPow X N) (expTensorPow Y N)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d₁ d₂ d_c X Y C hX hY hC n m hconv u v hu0 hu1 hv0 hv1
    exact catalytic_spectralLogMoment_cancellation hX hY hC n m hconv hu0 hu1 hv0 hv1
  · intro d₁ d₂ d_c X Y C hX hY hne hC n m hn hconv
    exact catalytic_block_rate_le_optimalSpectralRate hX hY hne hC hn hconv
  · intro d₁ d₂ X Y hX hY hne
    exact asymptotic_exact_and_catalytic_rate_le_optimalSpectralRate hX hY hne
  · intro d₁ d₂ X Y hX hY u v hu0 hu1 hv0 hv1 hrev
    exact impossibility_of_strict_reverse_spectralLogMoment hX hY hu0 hu1 hv0 hv1 hrev

/-- **Pillar II.2 — Zero-Intersection Strict Joint-Exponent Potential Slack Transfer Theorem**:
    For any zero-intersection source `X` and every strictly suboptimal rate `0 < r < R_*`,
    `U_X(x, y) ≥ r U_Y(x / r, y / r) + (1 - r / R_*) g_X(0, 0)` uniformly on `x, y ≥ 0` with
    strictly positive slack `Δ = (1 - r / R_*) g_X(0, 0) > 0`. -/
theorem pillar2_zero_intersection_strict_joint_exponent_slack_transfer :
    (∀ {d₁ d₂ : ℕ} {X : Experiment 2 d₁} {Y : Experiment 2 d₂},
      IsPairwiseNonOrthogonal X → IsPairwiseNonOrthogonal Y →
      0 < spectralLogMoment X 0 0 →
      ∀ {R_star : ℝ}, 0 < R_star →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        R_star * spectralLogMoment Y u v ≤ spectralLogMoment X u v) →
      ∀ {r : ℝ}, 0 < r → r < R_star →
      0 < (1 - r / R_star) * spectralLogMoment X 0 0 ∧
      ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        r * jointExponentPotential Y (x / r) (y / r) +
          (1 - r / R_star) * spectralLogMoment X 0 0 ≤
        jointExponentPotential X x y) ∧
    (∀ {d₁ d₂ : ℕ} {X : Experiment 2 d₁} {Y : Experiment 2 d₂},
      IsPairwiseNonOrthogonal X → IsPairwiseNonOrthogonal Y → Y 0 ≠ Y 1 →
      (LinearMap.range (Matrix.toLin' (supportProj (X 0)))) ⊓
        (LinearMap.range (Matrix.toLin' (supportProj (X 1)))) = ⊥ →
      ∀ {r : ℝ}, 0 < r → r < optimalSpectralRate X Y →
      0 < optimalSpectralRate X Y ∧
      0 < (1 - r / optimalSpectralRate X Y) * spectralLogMoment X 0 0 ∧
      ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        r * jointExponentPotential Y (x / r) (y / r) +
          (1 - r / optimalSpectralRate X Y) * spectralLogMoment X 0 0 ≤
        jointExponentPotential X x y) := by
  refine ⟨?_, ?_⟩
  · intro d₁ d₂ X Y hX hY hg0 R_star hR hdom r hr hlt
    exact zeroInter_jointExponent_strict_slack_transfer hX hY hg0 hR hdom hr hlt
  · intro d₁ d₂ X Y hX hY hne hzero r hr hlt
    exact zeroInter_optimalRate_jointExponent_slack_transfer hX hY hne hzero hr hlt

/-- **Pillar II.3 — Universal `N`-Block-to-Single-Copy Cyclic-Shift Physical Catalyst `CPTPMap` Theorem**:
    For **every** hypothesis count `h`, **every** dimension pair `d₁, d₂`, **every** valid pairwise
    non-orthogonal experiment pair `(X, Y)`, and **every** block length `N ≥ 1`, exact `N`-block
    convertibility `ExactConvertible (expTensorPow X N) (expTensorPow Y N)` explicitly constructs
    the finite-dimensional direct-sum catalyst `T = cyclicShiftCatalyst X Y N` of exact dimension
    `∑_{j = 0}^{N - 1} d₁^{N - 1 - j} d₂^j` and the finite-Kraus physical channel `cyclicShiftCPTP`
    witnessing `IsValidExperiment T`, `IsPairwiseNonOrthogonal T`,
    `CatalyticConvertibleWith X Y T`, and `CatalyticConvertible X Y`. -/
theorem pillar2_universal_cyclic_shift_physical_catalyst_cptp
    {h d₁ d₂ : ℕ} {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsPairwiseNonOrthogonal X) (hY : IsPairwiseNonOrthogonal Y)
    {N : ℕ} (hN : 1 ≤ N)
    (hblock : ExactConvertible (expTensorPow X N) (expTensorPow Y N)) :
    IsValidExperiment (cyclicShiftCatalyst X Y N) ∧
    IsPairwiseNonOrthogonal (cyclicShiftCatalyst X Y N) ∧
    CatalyticConvertibleWith X Y (cyclicShiftCatalyst X Y N) ∧
    CatalyticConvertible X Y :=
  exactBlockConvertible_imp_cyclicShift_catalytic hX hY hN hblock

/-! ## Pillar III: Local Contact-Order Minimum Quantum Transmission Dimension Law and Even-Order Realizations -/

/-- **Pillar III.1 — Local Contact-Order `p` Minimum Quantum Transmission Dimension Law
    `D(ε) = Θ(ε^{-1 + 1/p})` and `K_d(ε) = Θ(max{1, ε^{-2 + 2/p} / d²})`**:
    Combines the universal `1`-Lipschitz edge-penalty bounds on `realizedEdgePenalty`,
    the central-ball multiscale packing lower bound, the dyadic-annuli merged-axis grid upper
    bound, and the two-sided tight asymptotic scaling of `minSingleSystemDim` and
    `minBlockMessages` (with `d`-independent constants for all `d ≥ 2`). -/
theorem pillar3_contact_order_minimum_transmission_dimension_law :
    -- (a) Realized joint-exponent edge penalty satisfies `0 ≤ E_r(a, z) ≤ ‖a - z‖₁`
    (∀ {d : ℕ} {Y : Experiment 2 d}, IsPairwiseNonOrthogonal Y →
      ∀ {r : ℝ}, 0 < r → ∀ a z : ℝ × ℝ,
        0 ≤ realizedEdgePenalty Y r a z ∧ realizedEdgePenalty Y r a z ≤ l1Dist a z) ∧
    -- (b) Central-ball packing area lower bound `|𝒜| ≥ c_low ε^{-2 + 2/p}`
    (∀ (G : ContactOrderGeometry) {ρ₀ : ℝ}, 0 < ρ₀ →
      let R_cov : ℝ := G.C₁ * (1 + ρ₀ ^ G.p) / G.c₀
      let c_D : ℝ := ρ₀ / (3 * R_cov)
      let c_low : ℝ := (ρ₀ / (6 * R_cov)) ^ 2
      0 < c_low ∧ 0 < c_D ∧
      ∀ {ε : ℝ}, 0 < ε → ρ₀ * ε ^ (1 / G.p) ≤ G.interiorMargin →
        ∀ 𝒜 : Finset (ℝ × ℝ),
          EdgeSetCovers G ε 𝒜 { z ∈ ExponentBox G.H₁ G.H₂ | l1Dist z G.z₀ ≤ ρ₀ * ε ^ (1 / G.p) } →
          c_low * ε ^ (-2 + 2 / G.p) ≤ (𝒜.card : ℝ) ∧
          (∀ D : ℕ, 𝒜.card ≤ D ^ 2 / 4 → c_D * ε ^ (-1 + 1 / G.p) ≤ (D : ℝ))) ∧
    -- (c) Dyadic-annuli merged-axis grid upper bound `|𝒢₁|, |𝒢₂| ≤ C_D ε^{-1 + 1/p}`
    (∀ (G : ContactOrderGeometry),
      ∃ (C_D C_K : ℝ), 0 < C_D ∧ 0 < C_K ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          (∃ 𝒢₁ 𝒢₂ : Finset ℝ,
            ((𝒢₁.card : ℝ) ≤ C_D * ε ^ (-1 + 1 / G.p)) ∧
            ((𝒢₂.card : ℝ) ≤ C_D * ε ^ (-1 + 1 / G.p)) ∧
            EdgeSetCovers G ε (𝒢₁ ×ˢ 𝒢₂) (ExponentBox G.H₁ G.H₂)) ∧
          (∃ R₁ : QuantumTransmissionRecord,
            R₁.K = 1 ∧ RecordCoversBox G ε R₁ ∧
            (R₁.blockDim ⟨0, R₁.hK_pos⟩ : ℝ) ≤ 2 * C_D * ε ^ (-1 + 1 / G.p) + 2) ∧
          (∀ {d : ℕ}, 2 ≤ d →
            ∃ R_d : QuantumTransmissionRecord,
              (∀ ℓ : Fin R_d.K, R_d.blockDim ℓ ≤ d) ∧
              RecordCoversBox G ε R_d ∧
              (R_d.K : ℝ) ≤ C_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)))) ∧
    -- (d) Two-sided tight dimension & block-message laws `Θ(ε^{-1 + 1/p})` and `Θ(max{1, ε^{-2 + 2/p} / d²})`
    (∀ (G : ContactOrderGeometry),
      ∃ (ε₀ c_D C_D c_K C_K : ℝ),
        0 < ε₀ ∧ 0 < c_D ∧ 0 < C_D ∧ 0 < c_K ∧ 0 < C_K ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
          (c_D * ε ^ (-1 + 1 / G.p) ≤ (minSingleSystemDim G ε : ℝ) ∧
           (minSingleSystemDim G ε : ℝ) ≤ 2 * C_D * ε ^ (-1 + 1 / G.p) + 2) ∧
          (∀ {d : ℕ}, 2 ≤ d →
            c_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)) ≤ (minBlockMessages G ε d : ℝ) ∧
            (minBlockMessages G ε d : ℝ) ≤ C_K * max 1 (ε ^ (-2 + 2 / G.p) / ((d : ℝ) ^ 2)))) := by
  refine ⟨?_, ?_, dyadic_merged_axis_covering_upper_bounds,
    contact_order_minimum_transmission_dimension_law⟩
  · intro d Y hY r hr a z
    exact realizedEdgePenalty_bounds hY hr a z
  · intro G ρ₀ hρ₀
    exact central_ball_packing_lower_bound G hρ₀

/-- **Pillar III.2 — Explicit Zero-Intersection Quantum Realization for Every Even Contact Order
    `p = 2 m` (`∀ m ≥ 1`)**:
    Combines the nonnegative binomial coefficient splitting identity
    `D_+(A, B) - D_-(A, B) = P_Y(A, B) - P_X(A, B) = (A - 1)^{2 m} + (B - 1)^{2 m}` with the
    complete quantum realization theorem for `(evenContactExpX m, evenContactExpY m)`. -/
theorem pillar3_even_contact_order_quantum_realization {m : ℕ} (hm : 1 ≤ m) :
    (∀ A B : ℝ,
      polyDPlus m A B - polyDMinus m A B = (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m) ∧
      polyPY m A B - polyPX m A B = (A - 1) ^ (2 * m) + (B - 1) ^ (2 * m)) ∧
    (let X := evenContactExpX m
     let Y := evenContactExpY m
     let w₀ : ℝ × ℝ := (1 / 2, 1 / 2)
     IsValidExperiment X ∧ IsPairwiseNonOrthogonal X ∧
     IsValidExperiment Y ∧ IsPairwiseNonOrthogonal Y ∧
     (LinearMap.range (Matrix.toLin' (supportProj (X 0)))) ⊓
       (LinearMap.range (Matrix.toLin' (supportProj (X 1)))) = ⊥ ∧
     (LinearMap.range (Matrix.toLin' (supportProj (Y 0)))) ⊓
       (LinearMap.range (Matrix.toLin' (supportProj (Y 1)))) = ⊥ ∧
     (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
       spectralLogMoment Y u v ≤ spectralLogMoment X u v) ∧
     (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
       (spectralLogMoment X u v = spectralLogMoment Y u v ↔ (u, v) = w₀)) ∧
     optimalSpectralRate X Y = 1 ∧
     (∃ c_m C_m : ℝ, 0 < c_m ∧ c_m ≤ C_m ∧
       ∀ w : ℝ × ℝ, l2Dist w w₀ ≤ 1 / 8 →
         w.1 ∈ Set.Icc (0 : ℝ) 1 ∧ w.2 ∈ Set.Icc (0 : ℝ) 1 ∧
         c_m * (l2Dist w w₀) ^ (2 * m) ≤
           spectralLogMoment X w.1 w.2 - spectralLogMoment Y w.1 w.2 ∧
         spectralLogMoment X w.1 w.2 - spectralLogMoment Y w.1 w.2 ≤
           C_m * (l2Dist w w₀) ^ (2 * m))) :=
  ⟨polyDPlus_sub_polyDMinus_eq m, even_contact_order_quantum_realization hm⟩

end ZeroInterDuality
