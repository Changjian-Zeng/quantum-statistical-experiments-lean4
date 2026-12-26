module

public import QuantumCritical.Basic
public import QuantumCritical.MatrixCalculus
public import QuantumCritical.CriticalDecoupling.RootFidelityIntertwining
public import QuantumCritical.CriticalDecoupling.FiveDimCatalytic
public import QuantumCritical.CriticalDecoupling.LaurentBlackwell
public import QuantumCritical.CriticalDecoupling.FourteenDimNoCatalyst
public import QuantumCritical.CriticalDecoupling.DecouplingMaster
public import QuantumCritical.FMVW2025.FMVWBounds
public import QuantumCritical.FMVW2025.CircleHarmonic
public import QuantumCritical.FMVW2025.TrueTestingGap

/-!
# Quantum Critical Decoupling & FMVW Double Strictness — Top-Level L4 Master Synthesis

Single authoritative top-level entry point (`QuantumCritical/QuantumCriticalMaster.lean`) uniting
the two newly established pillars of the Quantum Experiment Formalization Line (`Q17` & `Q15`) on
the genuine physical Kraus-operator `CPTPMap` and finite-dimensional complex matrix foundation:

- **Pillar 1 (`QuantumCritical/CriticalDecoupling`, `Q17`)**:
  1. `master_theorem_I_rootFidelity_intertwining_and_catalytic_cancellation`:
     5-step pure-trace Hilbert–Schmidt Kraus intertwining rigidity (`M_T K_k = K_k M_E` for every
     Kraus operator `K_k` under root-fidelity preservation), off-diagonal zero-block preservation,
     and arbitrary natural-order moment invariance `Tr(σ₁ M_T^p) = Tr(ρ₁ M_E^p)` with universal
     multiplicative cancellation across arbitrary finite-dimensional faithful quantum catalysts;
  2. `master_theorem_II_q17_critical_yield_and_finite_catalyst_decoupling`:
     Two explicit pairs of faithful, noncommuting, two-sided irreducible quantum experiments —
     5-dimensional `(X5, Y5)` and 14-dimensional `(X14, Y14)` — sharing the **exact same optimal
     unassisted block-yield sequence** `M(n) = n - 1` for EVERY `n ≥ 1` and asymptotic rate `R = 1`,
     such that `(X5, Y5)` is activated at every block length `n ≥ 1` by an explicit 2D classical
     bit catalyst `K2`, whereas `(X14, Y14)` cannot be activated at ANY block length `n ≥ 1` by ANY
     finite-dimensional faithful quantum catalyst `K`.

- **Pillar 2 (`QuantumCritical/FMVW2025`, `Q15` vs `arXiv:2503.13379` §X)**:
  3. `master_theorem_III_q15_fmvw_published_bounds_matrix_evaluation`:
     On the explicit four rational full-rank Pauli qubit states `ρ₁ = (I - Y/2)/2`,
     `ρ₂ = (I - 2Y/3)/2`, `P = (I + Z/20)/2`, `Q = (I + X/20)/2` and every exponent
     `r ∈ [132014 / 1000000, 132023 / 1000000]`, under the matrix operator geometric mean
     `A #_t B`, the published FMVW direct objective (X.168) at `u = 10⁻⁵` and its full saddle value
     `fmvwDirectBound r` are strictly greater than `1 / 4999950000 > 2 × 10⁻¹⁰`, whereas the
     published strong-converse objective (X.169) is strictly `< 0` for all `h ∈ (0, 1)` (with
     supremum `0` over `h ∈ [0, 1)`);
  4. `master_theorem_IV_q15_circle_certificate_and_fmvw_double_strictness`:
     Via the oriented circle harmonic operator `circleM` and explicit rational certificate
     `M_cts ≻ 0` satisfying `M_cts^{⊗ n} ≼ₗ (P^{⊗ n} + Q^{⊗ n})^{1/2}` for all `n ∈ ℕ`, every
     `n ≥ 1` and every measurement effect `0 ≼ₗ T_n ≼ₗ I` on `(ℂ²)^{⊗ n}` with
     `max(Tr(P^{⊗ n} T_n).re, Tr(Q^{⊗ n} T_n).re) ≤ exp(-n r)` satisfies
     `Tr(ρ₁^{⊗ n} T_n).re ≤ 2^{1 / 30001} * exp(-353 * n / 538667955000)`, proving simultaneously
     that **true direct exponent `= 0 <` published direct bound (X.168)** and **true strong-converse
     exponent `≥ 353 / 538667955000 > 5 × 10⁻¹⁰ > 0 =` published strong-converse bound (X.169)**!

- **Grand Synthesis**:
  5. `quantum_critical_q17_q15_grand_master`:
     Unified crown theorem combining Pillar 1 (`Q17`) and Pillar 2 (`Q15`).

All top-level theorems are verified at compile time via `#guard_msgs in #print axioms` to depend
exclusively on Lean 4's three standard foundational axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorryAx`, zero custom axioms, and zero `native_decide`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical.Master

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate ComplexOrder
open QuantumCritical

/-! ## Master Theorem I: Root-Fidelity Kraus Intertwining & Universal Catalytic Moment Cancellation -/

/-- **Master Theorem I (Pillar 1 Foundation — Root-Fidelity Kraus Intertwining & Moment Rigidity)**:
    Under genuine physical `CPTPMap` channels (`∑_k K_kᴴ K_k = I`):
    1. **Kraus Intertwining Rigidity**: If `ρ₁, M_T ≻ 0`, `M_E` is Hermitian, `M_E ρ₁ M_E = ρ₀`,
       `M_T σ₁ M_T = σ₀`, `Φ(ρ₀) = σ₀`, `Φ(ρ₁) = σ₁`, and `Re Tr(σ₁ M_T) = Re Tr(ρ₁ M_E)`, then
       every Kraus operator strictly intertwines `M_E` and `M_T`: `M_T * Φ.K k = Φ.K k * M_E`;
    2. **Off-Diagonal Zero-Block Preservation**: Intertwined Hermitian projections preserve
       zero blocks (`P_E * ρ₁ * Q_E = 0 ⟹ P_T * σ₁ * Q_T = 0`);
    3. **All-Order Moment Invariance**: Intertwined Kraus operators preserve `Tr(σ₁ M_T^p) = Tr(ρ₁ M_E^p)`
       for every natural power `p ∈ ℕ`;
    4. **Universal Faithful Quantum Catalyst Cancellation**: Whenever `(X^{⊗ n} ⊗ₑ K) → (Y^{⊗ n} ⊗ₑ K)`
       holds for some `n ≥ 1` and some finite-dimensional faithful quantum catalyst `K` (`0 < d_k`)
       between equal-root-fidelity pairs, `Re Tr(X₁ M_X^p) = Re Tr(Y₁ M_Y^p)` for all `p ∈ ℕ`. -/
theorem master_theorem_I_rootFidelity_intertwining_and_catalytic_cancellation :
    (∀ {d₁ d₂ : ℕ} {ρ₀ ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
        {σ₀ σ₁ : Matrix (Fin d₂) (Fin d₂) ℂ}
        {M_E : Matrix (Fin d₁) (Fin d₁) ℂ} {M_T : Matrix (Fin d₂) (Fin d₂) ℂ},
      IsPD ρ₁ → M_E.IsHermitian → IsPD M_T →
      M_E * ρ₁ * M_E = ρ₀ → M_T * σ₁ * M_T = σ₀ →
      ∀ (Φ : CPTPMap d₁ d₂), Φ.apply ρ₀ = σ₀ → Φ.apply ρ₁ = σ₁ →
      (Matrix.trace (σ₁ * M_T)).re = (Matrix.trace (ρ₁ * M_E)).re →
      ∀ k : Fin Φ.r, M_T * Φ.K k = Φ.K k * M_E) ∧
    (∀ {d₁ d₂ : ℕ} {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {σ₁ : Matrix (Fin d₂) (Fin d₂) ℂ}
        {P_E Q_E : Matrix (Fin d₁) (Fin d₁) ℂ} {P_T Q_T : Matrix (Fin d₂) (Fin d₂) ℂ},
      Q_E.IsHermitian → Q_T.IsHermitian →
      ∀ (Φ : CPTPMap d₁ d₂), Φ.apply ρ₁ = σ₁ →
      (∀ k : Fin Φ.r, P_T * Φ.K k = Φ.K k * P_E) →
      (∀ k : Fin Φ.r, Q_T * Φ.K k = Φ.K k * Q_E) →
      P_E * ρ₁ * Q_E = 0 → P_T * σ₁ * Q_T = 0) ∧
    (∀ {d₁ d₂ : ℕ} {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {σ₁ : Matrix (Fin d₂) (Fin d₂) ℂ}
        {M_E : Matrix (Fin d₁) (Fin d₁) ℂ} {M_T : Matrix (Fin d₂) (Fin d₂) ℂ}
        (Φ : CPTPMap d₁ d₂), Φ.apply ρ₁ = σ₁ →
      (∀ k : Fin Φ.r, M_T * Φ.K k = Φ.K k * M_E) →
      ∀ p : ℕ, Matrix.trace (σ₁ * (M_T ^ p)) = Matrix.trace (ρ₁ * (M_E ^ p))) ∧
    (∀ {d₁ d₂ d_k : ℕ}
        {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {K : Experiment 2 d_k}
        {M_X : Matrix (Fin d₁) (Fin d₁) ℂ} {M_Y : Matrix (Fin d₂) (Fin d₂) ℂ}
        {n : ℕ},
      0 < d₁ → 0 < d₂ → 0 < d_k →
      IsPD (X 1) → IsPD (Y 1) → IsPD M_X → IsPD M_Y →
      M_X * X 1 * M_X = X 0 → M_Y * Y 1 * M_Y = Y 0 →
      (Matrix.trace (X 1 * M_X)).re = (Matrix.trace (Y 1 * M_Y)).re →
      IsFaithfulExperiment K →
      1 ≤ n →
      CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y n) K →
      ∀ p : ℕ, (Matrix.trace (X 1 * (M_X ^ p))).re = (Matrix.trace (Y 1 * (M_Y ^ p))).re) :=
  ⟨fun hρ₁ hME hMT hEqE hEqT Φ hΦ₀ hΦ₁ hFid =>
     kraus_intertwining_of_rootFidelity_eq hρ₁ hME hMT hEqE hEqT Φ hΦ₀ hΦ₁ hFid,
   fun hQE hQT Φ hΦ₁ hP hQ hz =>
     zero_block_preserved_of_intertwining hQE hQT Φ hΦ₁ hP hQ hz,
   fun Φ hΦ₁ hinter p =>
     moment_pow_preserved_of_intertwining Φ hΦ₁ hinter p,
   fun hd₁ hd₂ hdk hX₁ hY₁ hMX hMY hEqX hEqY hFid hK hn hconv p =>
     faithful_catalytic_moment_cancel hd₁ hd₂ hdk hX₁ hY₁ hMX hMY hEqX hEqY hFid hK hn hconv p⟩

/-! ## Master Theorem II: Q17 Critical Yield Sequence `M(n) = n - 1` & Finite-Catalyst Decoupling -/

/-- **Master Theorem II (Pillar 1 Main — `Q17` Critical Exact Yield & Complete Catalytic Decoupling)**:
    The explicit 5-dimensional pair `(X5, Y5)` and 14-dimensional pair `(X14, Y14)` are both
    two-sided faithful, genuinely noncommuting, and irreducible (`ℂ • I` joint commutant), share
    the **exact same optimal unassisted block-yield sequence** `M(n) = n - 1` for EVERY `n ≥ 1` and
    asymptotic conversion rate `R = lim_{n → ∞} (n - 1) / n = 1`, yet decouple completely under
    catalysis: `(X5, Y5)` is activated at all block lengths `n ≥ 1` by the 2D classical bit catalyst
    `K2`, while `(X14, Y14)` cannot be activated at ANY block length `n ≥ 1` by ANY finite-dimensional
    faithful quantum catalyst `K`. -/
theorem master_theorem_II_q17_critical_yield_and_finite_catalyst_decoupling :
    (IsFaithfulExperiment X5 ∧ IsFaithfulExperiment Y5 ∧
      (X5 0 * X5 1 ≠ X5 1 * X5 0 ∧ Y5 0 * Y5 1 ≠ Y5 1 * Y5 0) ∧
      IsIrreducibleExperiment X5 ∧ IsIrreducibleExperiment Y5) ∧
    (IsFaithfulExperiment X14 ∧ IsFaithfulExperiment Y14 ∧
      (X14 0 * X14 1 ≠ X14 1 * X14 0 ∧ Y14 0 * Y14 1 ≠ Y14 1 * Y14 0) ∧
      IsIrreducibleExperiment X14 ∧ IsIrreducibleExperiment Y14) ∧
    (∀ n : ℕ, 1 ≤ n → IsExactMaxYield X5 Y5 n (n - 1) ∧ IsExactMaxYield X14 Y14 n (n - 1)) ∧
    Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (1 : ℝ)) ∧
    (IsFaithfulExperiment K2 ∧ K2 0 * K2 1 = K2 1 * K2 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        CatalyticConvertibleWith (expTensorPow X5 n) (expTensorPow Y5 n) K2 ∧
        FaithfulCatalyticConvertible (expTensorPow X5 n) (expTensorPow Y5 n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ¬ FaithfulCatalyticConvertible (expTensorPow X14 n) (expTensorPow Y14 n) ∧
      ∀ (d_k : ℕ) (K : Experiment 2 d_k), 0 < d_k → IsFaithfulExperiment K →
        ¬ CatalyticConvertibleWith (expTensorPow X14 n) (expTensorPow Y14 n) K) :=
  q17_critical_yield_catalytic_decoupling_master

/-! ## Master Theorem III: Matrix-Level Evaluation of Published FMVW (2025) Bounds -/

/-- **Master Theorem III (Pillar 2 Published Side — FMVW (X.168) & (X.169) on Four Rational Qubits)**:
    On `ρ₁ = (I - Y/2)/2`, `ρ₂ = (I - 2Y/3)/2`, `P = (I + Z/20)/2`, `Q = (I + X/20)/2` under the
    `2 × 2` operator geometric mean `A #_t B = geomMean A B hA hB t`, for every exponent
    `r ∈ [132014 / 1000000, 132023 / 1000000]`:
    1. For all `s, t ∈ [0, 1]`, the direct bound functional at `u₀ = 10⁻⁵` satisfies
       `fmvwDirectObj r s t (1 / 100000) > 1 / 4999950000 > 2 / 10000000000`, and the saddle value
       satisfies `fmvwDirectBound r > 1 / 4999950000 > 2 / 10000000000`;
    2. For all `t ∈ ℝ` and all `h ∈ (0, 1)`, the strong-converse functional is strictly negative
       (`fmvwStrongConvObj ρ₁ ... < 0` and `fmvwStrongConvObj ρ₂ ... < 0`), so its supremum over
       `h ∈ [0, 1)` vanishes identically (`fmvwStrongConvSup = 0`) on both null states. -/
theorem master_theorem_III_q15_fmvw_published_bounds_matrix_evaluation :
    ∀ r : ℝ, InExponentInterval r →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 : ℝ) / 4999950000 < fmvwDirectObj r s t ((1 : ℝ) / 100000) ∧
        (2 : ℝ) / 10000000000 < fmvwDirectObj r s t ((1 : ℝ) / 100000)) ∧
      ((1 : ℝ) / 4999950000 < fmvwDirectBound r ∧
        (2 : ℝ) / 10000000000 < fmvwDirectBound r) ∧
      (∀ t : ℝ, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
        fmvwStrongConvObj rho1Q isPD_rho1Q r t h < 0 ∧
        fmvwStrongConvObj rho2Q isPD_rho2Q r t h < 0) ∧
      (∀ t : ℝ,
        fmvwStrongConvSup rho1Q isPD_rho1Q r t = 0 ∧
        fmvwStrongConvSup rho2Q isPD_rho2Q r t = 0) := by
  intro r hr
  refine ⟨fun s hs t ht => ?_, fmvwDirectBound_gt hr,
    fun t h hh => ⟨fmvwStrongConvObj_rho1Q_lt_zero hr t hh,
      fmvwStrongConvObj_rho2Q_lt_zero hr t hh⟩,
    fun t => fmvwStrongConvSup_eq_zero hr t⟩
  have hu0 := fmvwDirectObj_at_u0_gt hr hs ht
  exact ⟨hu0, lt_trans (by norm_num) hu0⟩

/-! ## Master Theorem IV: Oriented Circle Certificate, Finite-`n` Decay & FMVW Double Strictness -/

/-- **Master Theorem IV (Pillar 2 Main — Oriented Circle Certificate & FMVW Double Strictness)**:
    On the four rational full-rank Pauli qubit states `ρ₁, ρ₂, P, Q` and `(ℂ²)^{⊗ n}`:
    1. Both the oriented circle harmonic matrix `circleM ≻ 0` and its explicit rational lower
       certificate `M_cts ≻ 0` satisfy `circleM^{⊗ n} ≼ₗ (P^{⊗ n} + Q^{⊗ n})^{1/2}` and
       `M_cts^{⊗ n} ≼ₗ (P^{⊗ n} + Q^{⊗ n})^{1/2}` for all `n ∈ ℕ`;
    2. For every `r ∈ [132014 / 1000000, 132023 / 1000000]`, every `n ≥ 1`, and every measurement
       effect `0 ≼ₗ T_n ≼ₗ I` on `(ℂ²)^{⊗ n}` with `compTypeIIError n T_n ≤ exp(-n r)`,
       `Tr(ρ₁^{⊗ n} T_n).re ≤ 2^{1 / 30001} * exp(-353 * n / 538667955000)`;
    3. Simultaneously across the entire closed rational interval `r ∈ [132014/1000000, 132023/1000000]`:
       - **True direct error exponent `= 0 < 1 / 4999950000 < fmvwDirectBound r`**;
       - **Published strong-converse bound `= 0 < 5 × 10⁻¹⁰ < 353 / 538667955000 ≤` true asymptotic
         strong-converse exponent**! -/
theorem master_theorem_IV_q15_circle_certificate_and_fmvw_double_strictness :
    (IsPD circleM ∧ ∀ n : ℕ, matTensorPow circleM n ≼ₗ matPow (isPD_altSum n).1 (1 / 2)) ∧
    (IsFaithfulState rho1Q ∧ IsFaithfulState rho2Q ∧
      IsFaithfulState P_alt ∧ IsFaithfulState Q_alt ∧
      rho1Q * rho2Q = rho2Q * rho1Q ∧ P_alt * Q_alt ≠ Q_alt * P_alt) ∧
    (IsPD M_cts ∧ ∀ n : ℕ, matTensorPow M_cts n ≼ₗ matPow (isPD_altSum n).1 (1 / 2)) ∧
    (∀ r : ℝ, InExponentInterval r →
      (∀ (n : ℕ), 1 ≤ n → ∀ (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        IsEffect T → compTypeIIError n T ≤ Real.exp (-(n : ℝ) * r) →
        (Matrix.trace (matTensorPow rho1Q n * T)).re ≤
          (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000))) ∧
      (Tendsto (fun n : ℕ => optCompTypeIError n r) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (optCompTypeIError n r)) atTop (𝓝 (0 : ℝ)) ∧
        (1 : ℝ) / 4999950000 < fmvwDirectBound r ∧
        (2 : ℝ) / 10000000000 < fmvwDirectBound r) ∧
      ((∀ t : ℝ, fmvwStrongConvSup rho1Q isPD_rho1Q r t = 0 ∧
          fmvwStrongConvSup rho2Q isPD_rho2Q r t = 0) ∧
        (5 / 10000000000 : ℝ) < (353 / 538667955000 : ℝ) ∧
        (∀ n : ℕ, 1 ≤ n →
          (353 / 538667955000 : ℝ) - Real.log 2 / (30001 * (n : ℝ)) ≤
            -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r)) ∧
        (∀ᶠ n : ℕ in atTop,
          (5 / 10000000000 : ℝ) < -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r)))) := by
  have hm := q15_fmvw_double_strictness_master
  exact ⟨⟨isPD_circleM, circleM_tensorPow_le_sqrt_altSum⟩, hm.1, hm.2.1, hm.2.2⟩

/-! ## Crown Synthesis: Grand Master Theorem Uniting Q17 & Q15 -/

/-- **Grand Master Theorem (`Q17` Critical Yield Catalytic Decoupling & `Q15` FMVW Double Strictness)**:
    Single top-level synthesis combining Pillar 1 (`q17_critical_yield_catalytic_decoupling_master`)
    and Pillar 2 (`q15_fmvw_double_strictness_master`). -/
theorem quantum_critical_q17_q15_grand_master_synthesis :
    -- Pillar 1: Q17 Critical Yield Sequence M(n) = n - 1 & Complete Finite-Catalyst Decoupling
    ((IsFaithfulExperiment X5 ∧ IsFaithfulExperiment Y5 ∧
        (X5 0 * X5 1 ≠ X5 1 * X5 0 ∧ Y5 0 * Y5 1 ≠ Y5 1 * Y5 0) ∧
        IsIrreducibleExperiment X5 ∧ IsIrreducibleExperiment Y5) ∧
      (IsFaithfulExperiment X14 ∧ IsFaithfulExperiment Y14 ∧
        (X14 0 * X14 1 ≠ X14 1 * X14 0 ∧ Y14 0 * Y14 1 ≠ Y14 1 * Y14 0) ∧
        IsIrreducibleExperiment X14 ∧ IsIrreducibleExperiment Y14) ∧
      (∀ n : ℕ, 1 ≤ n → IsExactMaxYield X5 Y5 n (n - 1) ∧ IsExactMaxYield X14 Y14 n (n - 1)) ∧
      Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (1 : ℝ)) ∧
      (IsFaithfulExperiment K2 ∧ K2 0 * K2 1 = K2 1 * K2 0 ∧
        ∀ n : ℕ, 1 ≤ n →
          CatalyticConvertibleWith (expTensorPow X5 n) (expTensorPow Y5 n) K2 ∧
          FaithfulCatalyticConvertible (expTensorPow X5 n) (expTensorPow Y5 n)) ∧
      (∀ n : ℕ, 1 ≤ n →
        ¬ FaithfulCatalyticConvertible (expTensorPow X14 n) (expTensorPow Y14 n) ∧
        ∀ (d_k : ℕ) (K : Experiment 2 d_k), 0 < d_k → IsFaithfulExperiment K →
          ¬ CatalyticConvertibleWith (expTensorPow X14 n) (expTensorPow Y14 n) K)) ∧
    -- Pillar 2: Q15 Four Rational Qubits Matrix-Level Double Strictness of FMVW (2025)
    ((IsFaithfulState rho1Q ∧ IsFaithfulState rho2Q ∧
        IsFaithfulState P_alt ∧ IsFaithfulState Q_alt ∧
        rho1Q * rho2Q = rho2Q * rho1Q ∧ P_alt * Q_alt ≠ Q_alt * P_alt) ∧
      (IsPD M_cts ∧ ∀ n : ℕ, matTensorPow M_cts n ≼ₗ matPow (isPD_altSum n).1 (1 / 2)) ∧
      (∀ r : ℝ, InExponentInterval r →
        (∀ (n : ℕ), 1 ≤ n → ∀ (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
          IsEffect T → compTypeIIError n T ≤ Real.exp (-(n : ℝ) * r) →
          (Matrix.trace (matTensorPow rho1Q n * T)).re ≤
            (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000))) ∧
        (Tendsto (fun n : ℕ => optCompTypeIError n r) atTop (𝓝 (1 : ℝ)) ∧
          Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (optCompTypeIError n r)) atTop (𝓝 (0 : ℝ)) ∧
          (1 : ℝ) / 4999950000 < fmvwDirectBound r ∧
          (2 : ℝ) / 10000000000 < fmvwDirectBound r) ∧
        ((∀ t : ℝ, fmvwStrongConvSup rho1Q isPD_rho1Q r t = 0 ∧
            fmvwStrongConvSup rho2Q isPD_rho2Q r t = 0) ∧
          (5 / 10000000000 : ℝ) < (353 / 538667955000 : ℝ) ∧
          (∀ n : ℕ, 1 ≤ n →
            (353 / 538667955000 : ℝ) - Real.log 2 / (30001 * (n : ℝ)) ≤
              -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r)) ∧
          (∀ᶠ n : ℕ in atTop,
            (5 / 10000000000 : ℝ) < -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r))))) :=
  ⟨q17_critical_yield_catalytic_decoupling_master, q15_fmvw_double_strictness_master⟩

/-! ## Compile-Time Foundational Axiom Audit (`propext`, `Classical.choice`, `Quot.sound` ONLY) -/

/--
info: 'QuantumCritical.Master.master_theorem_I_rootFidelity_intertwining_and_catalytic_cancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_I_rootFidelity_intertwining_and_catalytic_cancellation

/--
info: 'QuantumCritical.Master.master_theorem_II_q17_critical_yield_and_finite_catalyst_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_II_q17_critical_yield_and_finite_catalyst_decoupling

/--
info: 'QuantumCritical.Master.master_theorem_III_q15_fmvw_published_bounds_matrix_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_III_q15_fmvw_published_bounds_matrix_evaluation

/--
info: 'QuantumCritical.Master.master_theorem_IV_q15_circle_certificate_and_fmvw_double_strictness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms master_theorem_IV_q15_circle_certificate_and_fmvw_double_strictness

/--
info: 'QuantumCritical.Master.quantum_critical_q17_q15_grand_master_synthesis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quantum_critical_q17_q15_grand_master_synthesis

end QuantumCritical.Master
