module

public import QuantumReversibility.Basic
public import QuantumReversibility.ReversibilityRateLock
public import QuantumReversibility.ExponentialZeroRationality
public import QuantumReversibility.BiasedCoinTightness
public import QuantumReversibility.ReciprocalOrderDuality

/-!
# Master Theorem Suite: Quantum Asymptotic Zero-Error Reversibility & Reciprocal-Order Duality

This top-level master module aggregates and re-exports the two complete algebraic-analytic
pillars of the finite-dimensional quantum statistical experiment theory:

## Pillar I: Rationalization of Asymptotic Zero-Error Reversibility & Tight Dimension Bounds
1. **Block Interconversion Rate Lock & Global Monotone Round-Trip Ratio Lock**
   (`ReversibilityRateLock.lean`):
   - `master_block_interconversion_rate_lock`: exact block CPTP interconversion `X^{⊗ q} ↔ Y^{⊗ p}`
     locks both unassisted and same-support catalytic asymptotic zero-error rates to `p / q` and
     `q / p` with round-trip product `1`;
   - `master_global_monotone_roundtrip_lock` and `master_global_monotone_roundtrip_lock_catalytic`:
     lossless round-trip rate `R(X → Y) R(Y → X) = 1` locks `log φ(X) = r log φ(Y)` across the
     entire monotone test family with unique `r = R(X → Y) > 0`;
   - `master_lieb_ruskai_cptp_inequality`: concrete operator-algebraic realization of an interior
     experiment monotone via `Φ(ρ σ⁻¹ ρ) - Φ(ρ) Φ(σ)⁻¹ Φ(ρ) ≥ 0`.
2. **Vandermonde Zero-Multiplicity Bound, Log-Partition Positive Variance, and Rational Coprime
   Dimension Bounds** (`ExponentialZeroRationality.lean`):
   - `master_vandermonde_derivs_nonvanishing` & `master_expSum_zeroOrder_bounds`: at every `z₀ ∈ ℂ`,
     the first `m` derivatives of an `m`-term positive distinct exponential sum cannot all vanish,
     bounding every complex zero multiplicity to `1 ≤ k ≤ m - 1`;
   - `master_log_partition_variance_pos`, `master_realPartSum_not_exp_affine`,
     `master_linear_growth_coeff_vanishing`, & `master_expSum_exists_complex_zero`:
     strict positivity of the Gibbs variance `(log Z)'' = Var_p(λ) > 0`, Fourier/Cauchy linear-growth
     vanishing of higher Taylor coefficients `j ≥ 2`, and unconditional existence of complex zeros;
   - `master_diff_eq_rational_coprime_bounds`: `f'_X f_Y = r f'_Y f_X` forces `r = p / q` with
     `Nat.Coprime p q`, `1 ≤ p ≤ m_X - 1 ≤ d_X - 1`, and `1 ≤ q ≤ m_Y - 1 ≤ d_Y - 1`;
   - `master_asymptotic_reversibility_three_way_equiv`: full three-way equivalence between
     `R(X → Y) R(Y → X) = 1`, uniform log-ratio proportionality, and bounded coprime block
     exact CPTP interconversion `X^{⊗ q} ↔ Y^{⊗ p}`.
3. **Simultaneous Tightness of Coprime Dimension Bounds `(d₁ - 1, d₂ - 1)`**
   (`BiasedCoinTightness.lean`):
   - `master_hamming_compression_exact` & `master_hamming_reconstruction_exact`: explicit general-`p`
     Kraus `CPTPMap` channels `(biasedCoinExp u)^{⊗ p} ↔ binomialExp u p`;
   - `master_coprime_dimension_bound_simultaneous_tightness`: for every `u ∈ (0, 1) \ {1/2}` and
     every coprime pair `p, q ≥ 1`, constructs full-rank binary quantum experiments `(E₁, E₂)` of
     dimensions `(p + 1, q + 1)` with `E₁^{⊗ q} ↔ E₂^{⊗ p}`, `R(E₁ → E₂) = p / q`, and
     simultaneous attainment `p = d₁ - 1`, `q = d₂ - 1`.

## Pillar II: Full-Spectrum Reciprocal-Order Duality & Petz Block Pullback Inequalities
4. **Matrix Involution `τ(P, Q) = (P, P^{1/2} Q^{-1} P^{1/2})`, Reciprocal-Order Duality
   `𝒥_d : Δ_d ↔ Δ_{1/d}`, and Petz Pullback Bounds** (`ReciprocalOrderDuality.lean`):
   - `master_involutionR_posDef`, `master_tauPair_involutive`, `master_tauPair_smul`,
     `master_involutionR_directSum`, & `master_involutionR_tensor`;
   - `master_reciprocal_scalar_order_identity`, `master_reciprocalOrderDual_involutive`, &
     `master_reciprocalOrderDualEquiv`: exact bidirectional involution `𝒥_{1/d}(𝒥_d φ) = φ`
     preserving the full positive-root spectrum, direct-sum additivity, and tensor multiplicativity;
   - `master_petz_pullback_single_block` & `master_petz_pullback_instrument`: exact first-row
     recovery `∑_μ S_μ(P'_μ) = P` and multiplicity-driven second-row sandwich upper bound
     `S_μ(R(P'_μ, Q'_μ)) ≤ (b_μ / a_λ) R(P, Q)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumReversibility

open Matrix BigOperators
open scoped ComplexOrder MatrixOrder

/-! ## Pillar I Exports -/

/-- Master export 1: Unconditional block interconversion asymptotic rate lock theorem. -/
theorem master_block_interconversion_rate_lock {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : IsFaithfulExperiment X) (hY : IsFaithfulExperiment Y)
    (hX_nt : IsNontrivialExperiment X)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hXY : ExactConvertible (expTensorPow X q) (expTensorPow Y p))
    (hYX : ExactConvertible (expTensorPow Y p) (expTensorPow X q)) :
    asymptoticRate X Y = (p : ℝ) / (q : ℝ) ∧
    asymptoticRateCatalytic X Y = (p : ℝ) / (q : ℝ) ∧
    asymptoticRate Y X = (q : ℝ) / (p : ℝ) ∧
    asymptoticRateCatalytic Y X = (q : ℝ) / (p : ℝ) ∧
    asymptoticRate X Y * asymptoticRate Y X = 1 ∧
    asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1 :=
  block_interconversion_rate_lock hX hY hX_nt hp hq hXY hYX

/-- Master export 2: Global multiplicative monotone round-trip ratio lock theorem (unassisted). -/
theorem master_global_monotone_roundtrip_lock {m d₁ d₂ : ℕ}
    (ℱ : Set (InteriorExperimentMonotone m))
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X) (hYvalid : IsValidExperiment Y)
    (hℱ_ne : ℱ.Nonempty)
    (hℱ_int : ∀ φ ∈ ℱ, φ.IsInteriorOn X ∧ φ.IsInteriorOn Y)
    (hround : asymptoticRate X Y * asymptoticRate Y X = 1) :
    0 < asymptoticRate X Y ∧
    (∀ φ ∈ ℱ, Real.log (φ.val X) = asymptoticRate X Y * Real.log (φ.val Y)) ∧
    ∃! r : ℝ, 0 < r ∧ ∀ φ ∈ ℱ, Real.log (φ.val X) = r * Real.log (φ.val Y) :=
  global_monotone_roundtrip_ratio_lock ℱ hXvalid hYvalid hℱ_ne hℱ_int hround

/-- Master export 3: Global multiplicative monotone round-trip ratio lock theorem (catalytic). -/
theorem master_global_monotone_roundtrip_lock_catalytic {m d₁ d₂ : ℕ}
    (ℱ : Set (InteriorExperimentMonotone m))
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X) (hYvalid : IsValidExperiment Y)
    (hℱ_ne : ℱ.Nonempty)
    (hℱ_int : ∀ φ ∈ ℱ, φ.IsInteriorOn X ∧ φ.IsInteriorOn Y)
    (hround : asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1) :
    0 < asymptoticRateCatalytic X Y ∧
    (∀ φ ∈ ℱ, Real.log (φ.val X) = asymptoticRateCatalytic X Y * Real.log (φ.val Y)) ∧
    ∃! r : ℝ, 0 < r ∧ ∀ φ ∈ ℱ, Real.log (φ.val X) = r * Real.log (φ.val Y) :=
  global_monotone_roundtrip_ratio_lock_catalytic ℱ hXvalid hYvalid hℱ_ne hℱ_int hround

/-- Master export 4: Lieb-Ruskai / Kadison-Schwarz operator inequality for CPTP maps. -/
theorem master_lieb_ruskai_cptp_inequality {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {ρ σ : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosDef) (hΦσ : (Φ.apply σ).PosDef) :
    (Φ.apply ρ * (Φ.apply σ)⁻¹ * Φ.apply ρ) ≼ₗ Φ.apply (ρ * σ⁻¹ * ρ) :=
  cptp_quad_inv_loewner Φ hρ hσ hΦσ

/-- Master export 5: Vandermonde derivative non-vanishing & zero-multiplicity bound `1 ≤ k ≤ m - 1`. -/
theorem master_vandermonde_zero_multiplicity_bound {m : ℕ} (hm : 2 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a : Fin m, 0 < w a)
    (z₀ : ℂ) :
    (¬ (∀ k : ℕ, k < m → iteratedDeriv k (expSum w lam) z₀ = 0)) ∧
    (expSum w lam z₀ = 0 →
      1 ≤ analyticZeroOrder (expSum w lam) z₀ ∧
      analyticZeroOrder (expSum w lam) z₀ ≤ m - 1) :=
  ⟨expSum_not_all_first_m_derivs_zero (by omega) hlam hw z₀,
   fun hz => ⟨(expSum_zeroOrder_bounds hm hlam hw hz).1,
              (expSum_zeroOrder_bounds hm hlam hw hz).2.1⟩⟩

/-- Master export 6: Log-partition strictly positive Gibbs variance, non-affineness, and
    unconditional complex zero existence. -/
theorem master_log_partition_variance_and_zero_existence {m : ℕ} (hm : 2 ≤ m)
    {w lam : Fin m → ℝ} (hlam : Function.Injective lam) (hw : ∀ a : Fin m, 0 < w a) :
    (∀ t : ℝ, deriv (deriv (logPartFn w lam)) t = gibbsVar w lam t ∧ 0 < gibbsVar w lam t) ∧
    (¬ ∃ α β : ℝ, ∀ t : ℝ, realPartSum w lam t = Real.exp (α * t + β)) ∧
    (∃ z₀ : ℂ, expSum w lam z₀ = 0) :=
  ⟨logPartFn_second_deriv_eq_gibbsVar hm hlam hw,
   realPartSum_not_exp_affine hm hlam hw,
   expSum_exists_complex_zero hm hlam hw⟩

/-- Master export 7: Fourier / Cauchy circle linear-growth higher Taylor coefficient vanishing. -/
theorem master_linear_growth_coeff_vanishing {g : ℂ → ℂ} (hg : Differentiable ℂ g) {C : ℝ}
    (hbound : ∀ j : ℕ, 1 ≤ j → ∀ L : ℝ, 0 < L →
      ‖((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j g 0)‖ * L ^ j ≤
        2 * (C * (1 + L) - (g 0).re)) :
    (∀ j : ℕ, 2 ≤ j → (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j g 0 = 0) ∧
    (∀ z : ℂ, g z = g 0 + deriv g 0 * z) :=
  entire_affine_of_linear_growth_coeffs hg hbound

/-- Master export 8: Differential identity `f'_X f_Y = r f'_Y f_X` forces rational coprime
    dimension bounds `1 ≤ p ≤ m_X - 1 ≤ d_X - 1` and `1 ≤ q ≤ m_Y - 1 ≤ d_Y - 1`. -/
theorem master_diff_eq_rational_coprime_bounds {m_X m_Y d_X d_Y : ℕ}
    (hmX : 2 ≤ m_X) (hdX : m_X ≤ d_X)
    (hmY : 2 ≤ m_Y) (hdY : m_Y ≤ d_Y)
    {w_X lam_X : Fin m_X → ℝ} (hlamX : Function.Injective lam_X) (hwX : ∀ a, 0 < w_X a)
    {w_Y lam_Y : Fin m_Y → ℝ} (hlamY : Function.Injective lam_Y) (hwY : ∀ b, 0 < w_Y b)
    {r : ℝ}
    (hdiffeq : ∀ z : ℂ,
      deriv (expSum w_X lam_X) z * expSum w_Y lam_Y z =
        (r : ℂ) * deriv (expSum w_Y lam_Y) z * expSum w_X lam_X z) :
    ∃ p q : ℕ,
      Nat.Coprime p q ∧
      r = (p : ℝ) / (q : ℝ) ∧
      1 ≤ p ∧ p ≤ m_X - 1 ∧ m_X - 1 ≤ d_X - 1 ∧
      1 ≤ q ∧ q ≤ m_Y - 1 ∧ m_Y - 1 ≤ d_Y - 1 :=
  expSum_diff_eq_forces_rational_coprime_bounds hmX hdX hmY hdY hlamX hwX hlamY hwY hdiffeq

/-- Master export 9: Three-way equivalence master theorem for asymptotic zero-error reversibility. -/
theorem master_asymptotic_reversibility_three_way_equiv {m d_X d_Y : ℕ}
    {X : QuantumExperiment m d_X} {Y : QuantumExperiment m d_Y}
    (hXvalid : IsValidExperiment X) (hYvalid : IsValidExperiment Y)
    (𝒞 : IdentificationCompleteFamily X Y) :
    ((asymptoticRate X Y * asymptoticRate Y X = 1) ↔
      (∃ r : ℝ, 0 < r ∧ ∀ φ ∈ 𝒞.family, Real.log (φ.val X) = r * Real.log (φ.val Y))) ∧
    ((∃ r : ℝ, 0 < r ∧ ∀ φ ∈ 𝒞.family, Real.log (φ.val X) = r * Real.log (φ.val Y)) ↔
      (∃ p q : ℕ,
        Nat.Coprime p q ∧
        1 ≤ p ∧ p ≤ d_X - 1 ∧
        1 ≤ q ∧ q ≤ d_Y - 1 ∧
        ExactConvertible (expTensorPow X q) (expTensorPow Y p) ∧
        ExactConvertible (expTensorPow Y p) (expTensorPow X q))) ∧
    ((asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1) ↔
      (asymptoticRate X Y * asymptoticRate Y X = 1)) :=
  asymptotic_reversibility_three_way_equiv hXvalid hYvalid 𝒞

/-- Master export 10: Simultaneous coprime dimension-bound tightness `(p = d₁ - 1, q = d₂ - 1)`
    for arbitrary bias `u ∈ (0, 1) \ {1/2}` and arbitrary coprime `p, q ≥ 1`. -/
theorem master_coprime_dimension_bound_simultaneous_tightness
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hne : u ≠ 1 / 2)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q) :
    ∃ (d₁ d₂ : ℕ) (E₁ : QuantumExperiment 2 d₁) (E₂ : QuantumExperiment 2 d₂),
      d₁ = p + 1 ∧ d₂ = q + 1 ∧
      Nat.Coprime p q ∧
      p = d₁ - 1 ∧ q = d₂ - 1 ∧
      IsFaithfulExperiment E₁ ∧ IsFaithfulExperiment E₂ ∧
      IsNontrivialExperiment E₁ ∧ IsNontrivialExperiment E₂ ∧
      ExactConvertible (expTensorPow E₁ q) (expTensorPow E₂ p) ∧
      ExactConvertible (expTensorPow E₂ p) (expTensorPow E₁ q) ∧
      asymptoticRate E₁ E₂ = (p : ℝ) / (q : ℝ) ∧
      asymptoticRateCatalytic E₁ E₂ = (p : ℝ) / (q : ℝ) ∧
      asymptoticRate E₂ E₁ = (q : ℝ) / (p : ℝ) ∧
      asymptoticRate E₁ E₂ * asymptoticRate E₂ E₁ = 1 :=
  coprime_dimension_bound_simultaneous_tightness hu0 hu1 hne hp hq hcop

/-! ## Pillar II Exports -/

/-- Master export 11: Positive-definite matrix involution `τ(P, Q) = (P, P^{1/2} Q⁻¹ P^{1/2})`
    positivity, involutivity, scalar homogeneity, and direct-sum / tensor compatibility. -/
theorem master_matrix_involution_properties {D₁ D₂ : ℕ}
    {P₁ Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {P₂ Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((involutionR P₁ Q₁).PosDef ∧ (involutionR P₁ Q₁).IsHermitian) ∧
    (tauPair (tauPair P₁ Q₁).1 (tauPair P₁ Q₁).2 = (P₁, Q₁)) ∧
    (tauPair ((a : ℂ) • P₁) ((b : ℂ) • Q₁) =
      ((a : ℂ) • P₁, ((a / b : ℝ) : ℂ) • involutionR P₁ Q₁)) ∧
    (involutionR (P₁ ⊕ₘ P₂) (Q₁ ⊕ₘ Q₂) = involutionR P₁ Q₁ ⊕ₘ involutionR P₂ Q₂) ∧
    (involutionR (P₁ ⊗ₘ P₂) (Q₁ ⊗ₘ Q₂) = involutionR P₁ Q₁ ⊗ₘ involutionR P₂ Q₂) :=
  ⟨involutionR_posDef hP₁ hQ₁,
   tauPair_involutive hP₁ hQ₁,
   tauPair_smul hP₁ hQ₁ ha hb,
   involutionR_matDirectSum hP₁ hQ₁ hP₂ hQ₂,
   involutionR_matTensor hP₁ hQ₁ hP₂ hQ₂⟩

/-- Master export 12: Full-spectrum reciprocal-order duality `𝒥_d : Δ_d ↔ Δ_{1/d}` involution
    and scalar/direct-sum/tensor preservation. -/
theorem master_reciprocal_order_duality_involution {d : ℝ} (hd : 0 < d)
    (φ : OrderSpectralTest d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a ^ d * (a / b) ^ (1 - d)) ^ (1 / d) = a ^ (1 / d) * b ^ (1 - 1 / d)) ∧
    ((reciprocalOrderDual (one_div_pos.mpr hd) (reciprocalOrderDual hd φ)).castOrder
      (one_div_one_div d) = φ) ∧
    (∀ {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef),
      (reciprocalOrderDual (one_div_pos.mpr hd) (reciprocalOrderDual hd φ)).val P Q hP hQ =
        φ.val P Q hP hQ) :=
  ⟨reciprocal_scalar_order_identity ha hb (ne_of_gt hd),
   reciprocalOrderDual_involutive hd φ,
   fun P Q hP hQ => reciprocalOrderDual_involutive_val hd φ P Q hP hQ⟩

/-- Master export 13: Petz block pullback instrument recovery and second-row sandwich bound. -/
theorem master_petz_pullback_instrument {d₁ d₂ M_out : ℕ}
    {P Q : Matrix (Fin d₁) (Fin d₁) ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    (P' Q' : Fin M_out → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hP' : ∀ μ, (P' μ).PosDef) (hQ' : ∀ μ, (Q' μ).PosDef)
    (L : Fin M_out → (Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ))
    (L_adj : Fin M_out → (Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₁) (Fin d₁) ℂ))
    (hdual : ∀ μ X Y, Matrix.trace (L μ X * Y) = Matrix.trace (X * L_adj μ Y))
    (hL_pos : ∀ μ Y, Y.PosSemidef → (L_adj μ Y).PosSemidef)
    (hunital_sum : ∑ μ : Fin M_out, L_adj μ 1 = 1)
    (hLQ : ∀ μ, L μ Q ≤ Q' μ)
    {a_lam : ℝ} (ha : 0 < a_lam)
    (b_mu : Fin M_out → ℝ) (hb : ∀ μ, (d₂ : ℝ) ≤ b_mu μ)
    (hmult : ∀ μ (i : Fin d₁),
      0 < (petz_intertwiner_posSemidef_and_trace_le (hdual μ) (hL_pos μ) hQ (hQ' μ) (hLQ μ)).1.isHermitian.eigenvalues i →
      a_lam ≤ ((Finset.univ.filter (fun j : Fin d₁ =>
        (petz_intertwiner_posSemidef_and_trace_le (hdual μ) (hL_pos μ) hQ (hQ' μ) (hLQ μ)).1.isHermitian.eigenvalues j =
        (petz_intertwiner_posSemidef_and_trace_le (hdual μ) (hL_pos μ) hQ (hQ' μ) (hLQ μ)).1.isHermitian.eigenvalues i)).card : ℝ)) :
    (∑ μ : Fin M_out, petzPullback P (P' μ) (L_adj μ) (P' μ) = P) ∧
    (∀ μ : Fin M_out,
      petzPullback P (P' μ) (L_adj μ) (involutionR (P' μ) (Q' μ)) ≤
        ((b_mu μ / a_lam : ℝ) : ℂ) • involutionR P Q) :=
  petzPullback_instrument_full_theorem hP hQ P' Q' hP' hQ' L L_adj hdual hL_pos
    hunital_sum hLQ ha b_mu hb hmult

end QuantumReversibility
