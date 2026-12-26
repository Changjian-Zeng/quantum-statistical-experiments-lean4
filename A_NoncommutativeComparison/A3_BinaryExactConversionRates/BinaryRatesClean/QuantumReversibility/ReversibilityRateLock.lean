module

public import QuantumReversibility.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Zero-Error Conversion Rates, Block Interconversion Lock, and Global Monotone Ratio Lock

This module formalizes the first algebraic-analytic pillar of asymptotic zero-error reversibility
for finite-hypothesis quantum statistical experiments:

1. **Asymptotic Zero-Error Conversion Rates**:
   - `AchievableRateExact` and `asymptoticRate`: unassisted multi-copy zero-error asymptotic
     conversion rate `R(X → Y) = sup { r ≥ 0 | ∃ N₀, ∀ n ≥ N₀, X^{⊗ n} → Y^{⊗ ⌊n r⌋} }`;
   - `AchievableRateCatalytic` and `asymptoticRateCatalytic`: same-support independent-return
     catalytic zero-error asymptotic conversion rate `R_cat(X → Y)`.
2. **Universal Multiplicative Interior Monotone Bounds & Catalytic Cancellation**:
   - `InteriorExperimentMonotone`: tensor-multiplicative, CPTP-monotone functionals taking
     strictly positive values on faithful catalysts and interior values `(0, 1)` on non-trivial
     experiments;
   - Concrete operator-algebraic realization `petzChiSquareMonotone`: proved from first principles
     via the Lieb-Ruskai / Kadison-Schwarz sum-of-squares matrix inequality
     `Φ(ρ σ⁻¹ ρ) - Φ(ρ) Φ(σ)⁻¹ Φ(ρ) = ∑_k Y_k Y_kᴴ ≽ 0`, providing an unconditional interior
     monotone for every faithful non-trivial quantum experiment!
   - `asymptoticRate_le_catalytic` and `asymptoticRateCatalytic_le_log_ratio`:
     `R(X → Y) ≤ R_cat(X → Y) ≤ log φ(X) / log φ(Y)` with blockwise cancellation of strictly
     positive catalyst factors.
3. **Block Interconversion Rate Lock Theorem**:
   - If `p, q ≥ 1` and `X^{⊗ q} ↔ Y^{⊗ p}` via exact CPTP channels, then both unassisted and
     same-support catalytic asymptotic rates satisfy `R(X → Y) = p / q`, `R(Y → X) = q / p`,
     and `R(X → Y) * R(Y → X) = 1`.
4. **Global Multiplicative Monotone Round-Trip Ratio Lock Theorem**:
   - Whenever `R(X → Y) * R(Y → X) = 1` (or `R_cat(X → Y) * R_cat(Y → X) = 1`), there exists a
     unique positive constant `r = R(X → Y) > 0` such that `log φ(X) = r * log φ(Y)` holds
     simultaneously across the entire family `ℱ` of legitimate interior monotone tests.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumReversibility

open Matrix BigOperators
open scoped ComplexConjugate ComplexOrder MatrixOrder

/-! ## 1. Asymptotic Zero-Error Conversion Rates (Unassisted and Same-Support Catalytic) -/

/-- Unassisted zero-error achievable conversion rate `r ≥ 0`: for every sufficiently large `n`,
    a single common CPTP channel converts `X^{⊗ n}` exactly into `Y^{⊗ ⌊n r⌋₊}`. -/
def AchievableRateExact {m d₁ d₂ : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ExactConvertible (expTensorPow X n) (expTensorPow Y ⌊(n : ℝ) * r⌋₊)

/-- Same-support catalytic zero-error achievable conversion rate `r ≥ 0`: for every sufficiently
    large `n`, `X^{⊗ n}` converts into `Y^{⊗ ⌊n r⌋₊}` using a finite-dimensional full-support
    independent-return catalyst. -/
def AchievableRateCatalytic {m d₁ d₂ : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    CatalyticConvertible (expTensorPow X n) (expTensorPow Y ⌊(n : ℝ) * r⌋₊)

/-- Unassisted asymptotic zero-error conversion rate `R(X → Y)`. -/
def asymptoticRate {m d₁ d₂ : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) : ℝ :=
  sSup { r : ℝ | AchievableRateExact X Y r }

/-- Same-support catalytic asymptotic zero-error conversion rate `R_cat(X → Y)`. -/
def asymptoticRateCatalytic {m d₁ d₂ : ℕ}
    (X : QuantumExperiment m d₁) (Y : QuantumExperiment m d₂) : ℝ :=
  sSup { r : ℝ | AchievableRateCatalytic X Y r }

lemma AchievableRateExact.toCatalytic {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂} {r : ℝ}
    (h : AchievableRateExact X Y r) :
    AchievableRateCatalytic X Y r := by
  rcases h with ⟨hr, N₀, hN⟩
  exact ⟨hr, N₀, fun n hn => (hN n hn).toCatalytic⟩

/-- Zero rate `r = 0` is always achievable for valid quantum experiments by partial trace. -/
lemma achievableRateExact_zero {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} (hX : IsValidExperiment X)
    (Y : QuantumExperiment m d₂) :
    AchievableRateExact X Y 0 := by
  refine ⟨le_refl 0, 0, fun n _ => ?_⟩
  rw [mul_zero, Nat.floor_zero]
  exact exactConvertible_discard_tensorPow hX (Nat.zero_le n)

lemma achievableRateCatalytic_zero {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} (hX : IsValidExperiment X)
    (Y : QuantumExperiment m d₂) :
    AchievableRateCatalytic X Y 0 :=
  (achievableRateExact_zero hX Y).toCatalytic

/-! ## 2. Multiplicative Interior Monotones & Catalytic Cancellation -/

/-- A tensor-multiplicative CPTP-nondecreasing experiment test `φ`:
    - Defined on a domain `Dom` containing the 1D trivial experiment and all faithful experiments;
    - Strictly positive on all faithful experiments (so independent-return catalysts cancel);
    - Multiplicative under tensor products `φ(A ⊗ B) = φ(A) * φ(B)`;
    - Non-decreasing under common zero-error CPTP channels `A → B ⟹ φ(A) ≤ φ(B)`. -/
structure InteriorExperimentMonotone (m : ℕ) where
  Dom : ∀ {d : ℕ}, QuantumExperiment m d → Prop
  val : ∀ {d : ℕ}, QuantumExperiment m d → ℝ
  dom_unit : Dom (fun _ : Fin m => (1 : Matrix (Fin 1) (Fin 1) ℂ))
  val_unit : val (fun _ : Fin m => (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1
  dom_faithful : ∀ {d : ℕ} {C : QuantumExperiment m d},
    0 < d → IsFaithfulExperiment C → Dom C
  val_pos_of_faithful : ∀ {d : ℕ} {C : QuantumExperiment m d},
    0 < d → IsFaithfulExperiment C → 0 < val C
  dom_tensor : ∀ {d₁ d₂ : ℕ} {A : QuantumExperiment m d₁} {B : QuantumExperiment m d₂},
    Dom A → Dom B → Dom (A ⊗ₑ B)
  val_tensor : ∀ {d₁ d₂ : ℕ} {A : QuantumExperiment m d₁} {B : QuantumExperiment m d₂},
    Dom A → Dom B → val (A ⊗ₑ B) = val A * val B
  cptp_mono : ∀ {d₁ d₂ : ℕ} {A : QuantumExperiment m d₁} {B : QuantumExperiment m d₂},
    Dom A → Dom B → ExactConvertible A B → val A ≤ val B

/-- Predicate stating that `φ` takes interior values strictly in `(0, 1)` on `X`. -/
def InteriorExperimentMonotone.IsInteriorOn {m d : ℕ}
    (φ : InteriorExperimentMonotone m) (X : QuantumExperiment m d) : Prop :=
  φ.Dom X ∧ 0 < φ.val X ∧ φ.val X < 1

lemma InteriorExperimentMonotone.dom_tensorPow {m d : ℕ}
    (φ : InteriorExperimentMonotone m) {X : QuantumExperiment m d} (hX : φ.Dom X) :
    ∀ n : ℕ, φ.Dom (expTensorPow X n)
  | 0 => φ.dom_unit
  | n + 1 => φ.dom_tensor (φ.dom_tensorPow hX n) hX

lemma InteriorExperimentMonotone.val_tensorPow {m d : ℕ}
    (φ : InteriorExperimentMonotone m) {X : QuantumExperiment m d} (hX : φ.Dom X) :
    ∀ n : ℕ, φ.val (expTensorPow X n) = (φ.val X) ^ n
  | 0 => φ.val_unit
  | n + 1 => by
    change φ.val (expTensorPow X n ⊗ₑ X) = (φ.val X) ^ (n + 1)
    rw [φ.val_tensor (φ.dom_tensorPow hX n) hX, φ.val_tensorPow hX n, pow_succ]

/-- Blockwise catalytic cancellation: `CatalyticConvertible (X^{⊗ n}) (Y^{⊗ k})` implies
    `φ(X)^n ≤ φ(Y)^k`, because the faithful catalyst contributes a strictly positive factor `φ(C) > 0`
    on both sides of `φ(X^{⊗ n} ⊗ C) ≤ φ(Y^{⊗ k} ⊗ C)`. -/
theorem InteriorExperimentMonotone.pow_le_of_catalytic {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : φ.Dom X) (hY : φ.Dom Y) (n k : ℕ)
    (hconv : CatalyticConvertible (expTensorPow X n) (expTensorPow Y k)) :
    (φ.val X) ^ n ≤ (φ.val Y) ^ k := by
  rcases hconv with ⟨d_c, C, hdc, hCf, hcat⟩
  have hCdom : φ.Dom C := φ.dom_faithful hdc hCf
  have hCpos : 0 < φ.val C := φ.val_pos_of_faithful hdc hCf
  have hle := φ.cptp_mono
    (φ.dom_tensor (φ.dom_tensorPow hX n) hCdom)
    (φ.dom_tensor (φ.dom_tensorPow hY k) hCdom) hcat
  rw [φ.val_tensor (φ.dom_tensorPow hX n) hCdom,
      φ.val_tensor (φ.dom_tensorPow hY k) hCdom,
      φ.val_tensorPow hX n, φ.val_tensorPow hY k] at hle
  exact le_of_mul_le_mul_right hle hCpos

/-- Pointwise achievable rate upper bound: every same-support catalytic achievable rate `r`
    satisfies `r ≤ log φ(X) / log φ(Y)`. -/
theorem InteriorExperimentMonotone.le_log_ratio_of_achievableCatalytic {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : φ.IsInteriorOn X) (hY : φ.IsInteriorOn Y)
    {r : ℝ} (hr : AchievableRateCatalytic X Y r) :
    r ≤ Real.log (φ.val X) / Real.log (φ.val Y) := by
  rcases hr with ⟨hr0, N₀, hN⟩
  have hlogY_neg : Real.log (φ.val Y) < 0 := Real.log_neg hY.2.1 hY.2.2
  -- For every n ≥ max N₀ 1, we show r - 1 / n ≤ log φ(X) / log φ(Y)
  have hstep : ∀ n : ℕ, max N₀ 1 ≤ n →
      r - 1 / (n : ℝ) ≤ Real.log (φ.val X) / Real.log (φ.val Y) := by
    intro n hn
    have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hpow := φ.pow_le_of_catalytic hX.1 hY.1 n ⌊(n : ℝ) * r⌋₊ (hN n hnN)
    have hlog := Real.log_le_log (pow_pos hX.2.1 n) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    -- Divide by Real.log (φ.val Y) < 0, reversing inequality
    have hfl_le : (⌊(n : ℝ) * r⌋₊ : ℝ) ≤ (n : ℝ) * (Real.log (φ.val X) / Real.log (φ.val Y)) := by
      have hneg : 0 < -Real.log (φ.val Y) := neg_pos.mpr hlogY_neg
      have h1 : (⌊(n : ℝ) * r⌋₊ : ℝ) * (-Real.log (φ.val Y)) ≤
          (n : ℝ) * (-Real.log (φ.val X)) := by linarith
      have h2 := (le_div_iff₀ hneg).mpr h1
      have hrw : (n : ℝ) * (-Real.log (φ.val X)) / (-Real.log (φ.val Y)) =
          (n : ℝ) * (Real.log (φ.val X) / Real.log (φ.val Y)) := by
        rw [mul_div_assoc, neg_div_neg_eq]
      rwa [hrw] at h2
    have hsub_lt : (n : ℝ) * r - 1 < (⌊(n : ℝ) * r⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor ((n : ℝ) * r)
    have hmul_le : (n : ℝ) * r - 1 ≤ (n : ℝ) * (Real.log (φ.val X) / Real.log (φ.val Y)) :=
      le_trans (le_of_lt hsub_lt) hfl_le
    have hdiv := div_le_div_of_nonneg_right hmul_le (le_of_lt hn_pos)
    have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hlhs : ((n : ℝ) * r - 1) / (n : ℝ) = r - 1 / (n : ℝ) := by
      rw [sub_div, mul_div_cancel_left₀ r hne_n]
    have hrhs : (n : ℝ) * (Real.log (φ.val X) / Real.log (φ.val Y)) / (n : ℝ) =
        Real.log (φ.val X) / Real.log (φ.val Y) :=
      mul_div_cancel_left₀ _ hne_n
    rwa [hlhs, hrhs] at hdiv
  by_contra hgt
  push Not at hgt
  set B := Real.log (φ.val X) / Real.log (φ.val Y)
  have hδ : 0 < r - B := sub_pos.mpr hgt
  let M : ℕ := max (max N₀ 1) (⌈1 / (r - B)⌉₊ + 1)
  have hM_ge : max N₀ 1 ≤ M := le_max_left _ _
  have hM_ceil : ⌈1 / (r - B)⌉₊ + 1 ≤ M := le_max_right _ _
  have hM_gt : 1 / (r - B) < (M : ℝ) := by
    calc 1 / (r - B) ≤ (⌈1 / (r - B)⌉₊ : ℝ) := Nat.le_ceil _
      _ < (⌈1 / (r - B)⌉₊ : ℝ) + 1 := lt_add_one _
      _ ≤ (M : ℝ) := by exact_mod_cast hM_ceil
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos zero_lt_one hδ) hM_gt
  have hinv_lt : 1 / (M : ℝ) < r - B := (div_lt_iff₀ hM_pos).mpr <| by
    have := (div_lt_iff₀ hδ).mp hM_gt
    linarith
  have hle := hstep M hM_ge
  linarith

lemma InteriorExperimentMonotone.bddAbove_achievableCatalytic {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : φ.IsInteriorOn X) (hY : φ.IsInteriorOn Y) :
    BddAbove { r : ℝ | AchievableRateCatalytic X Y r } :=
  ⟨Real.log (φ.val X) / Real.log (φ.val Y),
    fun _ hr => φ.le_log_ratio_of_achievableCatalytic hX hY hr⟩

lemma InteriorExperimentMonotone.bddAbove_achievableExact {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : φ.IsInteriorOn X) (hY : φ.IsInteriorOn Y) :
    BddAbove { r : ℝ | AchievableRateExact X Y r } :=
  ⟨Real.log (φ.val X) / Real.log (φ.val Y),
    fun _ hr => φ.le_log_ratio_of_achievableCatalytic hX hY hr.toCatalytic⟩

/-- Universal catalytic asymptotic rate inequality `R_cat(X → Y) ≤ log φ(X) / log φ(Y)`. -/
theorem InteriorExperimentMonotone.asymptoticRateCatalytic_le_log_ratio {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X)
    (hX : φ.IsInteriorOn X) (hY : φ.IsInteriorOn Y) :
    asymptoticRateCatalytic X Y ≤ Real.log (φ.val X) / Real.log (φ.val Y) :=
  csSup_le ⟨0, achievableRateCatalytic_zero hXvalid Y⟩
    (fun _ hr => φ.le_log_ratio_of_achievableCatalytic hX hY hr)

/-- Unassisted rate is bounded above by catalytic rate and by `log φ(X) / log φ(Y)`. -/
theorem InteriorExperimentMonotone.asymptoticRate_le_catalytic {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X)
    (hX : φ.IsInteriorOn X) (hY : φ.IsInteriorOn Y) :
    asymptoticRate X Y ≤ asymptoticRateCatalytic X Y :=
  csSup_le_csSup (φ.bddAbove_achievableCatalytic hX hY)
    ⟨0, achievableRateExact_zero hXvalid Y⟩
    (fun _ hr => hr.toCatalytic)

theorem InteriorExperimentMonotone.asymptoticRate_le_log_ratio {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X)
    (hX : φ.IsInteriorOn X) (hY : φ.IsInteriorOn Y) :
    asymptoticRate X Y ≤ Real.log (φ.val X) / Real.log (φ.val Y) :=
  le_trans (φ.asymptoticRate_le_catalytic hXvalid hX hY)
    (φ.asymptoticRateCatalytic_le_log_ratio hXvalid hX hY)

lemma asymptoticRate_nonneg {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X)
    (hX : φ.IsInteriorOn X) (hY : φ.IsInteriorOn Y) :
    0 ≤ asymptoticRate X Y :=
  le_csSup (φ.bddAbove_achievableExact hX hY) (achievableRateExact_zero hXvalid Y)

lemma asymptoticRateCatalytic_nonneg {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X)
    (hX : φ.IsInteriorOn X) (hY : φ.IsInteriorOn Y) :
    0 ≤ asymptoticRateCatalytic X Y :=
  le_csSup (φ.bddAbove_achievableCatalytic hX hY) (achievableRateCatalytic_zero hXvalid Y)

/-! ## 3. Concrete Quantum Operator Realization: Petz `χ²` Affinity Monotone -/

/-- For positive definite `σ` and Hermitian `ρ`, the Petz `χ²`-divergence trace
    `Re Tr(ρ σ⁻¹ ρ)` satisfies `Re Tr(ρ σ⁻¹ ρ) ≥ 1` on trace-one density matrices, with
    strict inequality whenever `ρ ≠ σ`, and data-processing monotonicity under all CPTP maps. -/
def petzChiSqTrace {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace (ρ * σ⁻¹ * ρ)).re

/-- Inverse of `CFC.sqrt σ` for a positive definite matrix `σ`. -/
lemma posDef_sqrt {d : ℕ} {σ : Matrix (Fin d) (Fin d) ℂ} (hσ : σ.PosDef) :
    (CFC.sqrt σ).PosDef := by
  have hpsd : (CFC.sqrt σ).PosSemidef := (CFC.sqrt_nonneg σ).posSemidef
  have hsq : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt σ) := by
    have hu : IsUnit (CFC.sqrt σ * CFC.sqrt σ) := hsq.symm ▸ hσ.isUnit
    exact isUnit_of_mul_isUnit_left hu
  exact hpsd.posDef_iff_isUnit.mpr hunit

lemma sqrt_inv_mul_sqrt_inv {d : ℕ} {σ : Matrix (Fin d) (Fin d) ℂ} (hσ : σ.PosDef) :
    (CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹ = σ⁻¹ := by
  have hsq_pd : (CFC.sqrt σ).PosDef := posDef_sqrt hσ
  have hdet : IsUnit (CFC.sqrt σ).det := isUnit_iff_isUnit_det _ |>.mp hsq_pd.isUnit
  have hsq : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  symm
  apply Matrix.inv_eq_right_inv
  calc σ * ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹)
    _ = (CFC.sqrt σ * CFC.sqrt σ) * ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹) :=
      congrArg (fun M => M * ((CFC.sqrt σ)⁻¹ * (CFC.sqrt σ)⁻¹)) hsq.symm
    _ = CFC.sqrt σ * (CFC.sqrt σ * (CFC.sqrt σ)⁻¹) * (CFC.sqrt σ)⁻¹ := by
      simp [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]

/-- **Lieb-Ruskai / Kadison-Schwarz Operator Inequality for CPTP Maps**:
    For every CPTP channel `Φ`, Hermitian `ρ`, and positive definite `σ` such that `Φ(σ)` is
    positive definite, `Φ(ρ) Φ(σ)⁻¹ Φ(ρ) ≼ₗ Φ(ρ σ⁻¹ ρ)`. -/
theorem cptp_quad_inv_loewner {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {ρ σ : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosDef) (hΦσ : (Φ.apply σ).PosDef) :
    (Φ.apply ρ * (Φ.apply σ)⁻¹ * Φ.apply ρ) ≼ₗ Φ.apply (ρ * σ⁻¹ * ρ) := by
  let S := CFC.sqrt σ
  let Sinv := S⁻¹
  have hS_pd : S.PosDef := posDef_sqrt hσ
  have hS_herm : S.IsHermitian := hS_pd.isHermitian
  have hSinv_herm : Sinv.IsHermitian := hS_pd.inv.isHermitian
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det _).mp hS_pd.isUnit
  have hS2 : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hSinv2 : Sinv * Sinv = σ⁻¹ := sqrt_inv_mul_sqrt_inv hσ
  let ρ' := Φ.apply ρ
  let σ' := Φ.apply σ
  have hρ'_herm : ρ'.IsHermitian := by
    dsimp only [ρ']
    unfold CPTPMap.apply
    rw [IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [conjTranspose_mul, Matrix.mul_assoc, hρ.eq]
  have hσ'inv_herm : (σ'⁻¹).IsHermitian := hΦσ.inv.isHermitian
  have hσ'_det : IsUnit σ'.det := (isUnit_iff_isUnit_det _).mp hΦσ.isUnit
  let N : Matrix (Fin d₂) (Fin d₂) ℂ := ρ' * σ'⁻¹
  have hNH : Nᴴ = σ'⁻¹ * ρ' := by
    simp [N, conjTranspose_mul, hρ'_herm.eq, hσ'inv_herm.eq]
  let Y : Fin Φ.r → Matrix (Fin d₂) (Fin d₁) ℂ :=
    fun k => Φ.K k * ρ * Sinv - N * Φ.K k * S
  have hsum_psd : IsPSD (∑ k : Fin Φ.r, Y k * (Y k)ᴴ) :=
    isPSD_sum Finset.univ _ (fun k _ => by simpa using (isPSD_one d₁).conj (Y k))
  have hid : (∑ k : Fin Φ.r, Y k * (Y k)ᴴ) =
      Φ.apply (ρ * σ⁻¹ * ρ) - (ρ' * σ'⁻¹ * ρ') := by
    have hterm : ∀ k : Fin Φ.r,
        Y k * (Y k)ᴴ =
          Φ.K k * (ρ * σ⁻¹ * ρ) * (Φ.K k)ᴴ -
          (Φ.K k * ρ * (Φ.K k)ᴴ) * Nᴴ -
          N * (Φ.K k * ρ * (Φ.K k)ᴴ) +
          N * (Φ.K k * σ * (Φ.K k)ᴴ) * Nᴴ := by
      intro k
      have hYh : (Y k)ᴴ = Sinv * ρ * (Φ.K k)ᴴ - S * (Φ.K k)ᴴ * Nᴴ := by
        simp [Y, conjTranspose_sub, conjTranspose_mul, hSinv_herm.eq, hS_herm.eq, hρ.eq,
          Matrix.mul_assoc]
      have hSS : Sinv * S = 1 := Matrix.nonsing_inv_mul S hS_det
      have hSS' : S * Sinv = 1 := Matrix.mul_nonsing_inv S hS_det
      rw [hYh]
      simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have t1 : Φ.K k * (ρ * (Sinv * (Sinv * (ρ * (Φ.K k)ᴴ)))) =
          Φ.K k * (ρ * σ⁻¹ * ρ) * (Φ.K k)ᴴ := by
        have : Sinv * (Sinv * (ρ * (Φ.K k)ᴴ)) = σ⁻¹ * (ρ * (Φ.K k)ᴴ) := by
          rw [← Matrix.mul_assoc Sinv Sinv, hSinv2]
        rw [this]; simp [Matrix.mul_assoc]
      have t2 : Φ.K k * (ρ * (Sinv * (S * ((Φ.K k)ᴴ * Nᴴ)))) =
          (Φ.K k * ρ * (Φ.K k)ᴴ) * Nᴴ := by
        have : Sinv * (S * ((Φ.K k)ᴴ * Nᴴ)) = (Φ.K k)ᴴ * Nᴴ := by
          rw [← Matrix.mul_assoc Sinv S, hSS, Matrix.one_mul]
        rw [this]; simp [Matrix.mul_assoc]
      have t3 : N * (Φ.K k * (S * (Sinv * (ρ * (Φ.K k)ᴴ)))) =
          N * (Φ.K k * ρ * (Φ.K k)ᴴ) := by
        have : S * (Sinv * (ρ * (Φ.K k)ᴴ)) = ρ * (Φ.K k)ᴴ := by
          rw [← Matrix.mul_assoc S Sinv, hSS', Matrix.one_mul]
        rw [this]; simp [Matrix.mul_assoc]
      have t4 : N * (Φ.K k * (S * (S * ((Φ.K k)ᴴ * Nᴴ)))) =
          N * (Φ.K k * σ * (Φ.K k)ᴴ) * Nᴴ := by
        have : S * (S * ((Φ.K k)ᴴ * Nᴴ)) = σ * ((Φ.K k)ᴴ * Nᴴ) := by
          rw [← Matrix.mul_assoc S S, hS2]
        rw [this]; simp [Matrix.mul_assoc]
      rw [t1, t2, t3, t4]
      simp only [Matrix.mul_assoc]
      abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ x : Fin Φ.r, Φ.K x * ρ * (Φ.K x)ᴴ * Nᴴ) = ρ' * Nᴴ := by
      rw [← Finset.sum_mul]; rfl
    have hs2 : (∑ x : Fin Φ.r, N * (Φ.K x * ρ * (Φ.K x)ᴴ)) = N * ρ' := by
      rw [← Finset.mul_sum]; rfl
    have hs3 : (∑ x : Fin Φ.r, N * (Φ.K x * σ * (Φ.K x)ᴴ) * Nᴴ) = N * σ' * Nᴴ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
    rw [hs1, hs2, hs3]
    have hcancel : N * σ' * Nᴴ = ρ' * σ'⁻¹ * ρ' := by
      calc N * σ' * Nᴴ
        _ = ρ' * (σ'⁻¹ * σ') * (σ'⁻¹ * ρ') := by simp [N, hNH, Matrix.mul_assoc]
        _ = ρ' * σ'⁻¹ * ρ' := by
          rw [Matrix.nonsing_inv_mul σ' hσ'_det, Matrix.mul_one, Matrix.mul_assoc]
    have hNρ : N * ρ' = ρ' * σ'⁻¹ * ρ' := rfl
    have hρNH : ρ' * Nᴴ = ρ' * σ'⁻¹ * ρ' := by simp [hNH, Matrix.mul_assoc]
    rw [hcancel, hNρ, hρNH]
    change Φ.apply (ρ * σ⁻¹ * ρ) - (ρ' * σ'⁻¹ * ρ') - (ρ' * σ'⁻¹ * ρ') + (ρ' * σ'⁻¹ * ρ') =
      Φ.apply (ρ * σ⁻¹ * ρ) - (ρ' * σ'⁻¹ * ρ')
    abel
  rw [LoewnerLE, ← hid]
  exact hsum_psd

/-- Data-processing monotonicity of `petzChiSqTrace` under CPTP channels:
    `petzChiSqTrace (Φ ρ) (Φ σ) ≤ petzChiSqTrace ρ σ`. -/
theorem petzChiSqTrace_cptp_le {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    {ρ σ : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.PosDef) (hΦσ : (Φ.apply σ).PosDef) :
    petzChiSqTrace (Φ.apply ρ) (Φ.apply σ) ≤ petzChiSqTrace ρ σ := by
  have hloew := cptp_quad_inv_loewner Φ hρ hσ hΦσ
  have htr := hloew.trace_re_le
  rw [Φ.map_trace] at htr
  exact htr

/-- Lower bound `1 ≤ petzChiSqTrace ρ σ` for faithful states, with strict inequality `1 < petzChiSqTrace ρ σ`
    whenever `ρ ≠ σ`. -/
theorem one_le_petzChiSqTrace {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsFaithfulState ρ) (hσ : IsFaithfulState σ) :
    1 ≤ petzChiSqTrace ρ σ ∧ (ρ ≠ σ → 1 < petzChiSqTrace ρ σ) := by
  have hσ_pd : σ.PosDef := isPD_iff_posDef.mp hσ.1
  have hρ_herm : ρ.IsHermitian := hρ.1.1
  have hσ_herm : σ.IsHermitian := hσ.1.1
  let S := CFC.sqrt σ
  let Sinv := S⁻¹
  have hS_pd : S.PosDef := posDef_sqrt hσ_pd
  have hSinv_pd : Sinv.PosDef := hS_pd.inv
  have hSinv_herm : Sinv.IsHermitian := hSinv_pd.isHermitian
  have hSinv_det : IsUnit Sinv.det := (isUnit_iff_isUnit_det _).mp hSinv_pd.isUnit
  have hSinv2 : Sinv * Sinv = σ⁻¹ := sqrt_inv_mul_sqrt_inv hσ_pd
  have hσ_det : IsUnit σ.det := (isUnit_iff_isUnit_det _).mp hσ_pd.isUnit
  let Z : Matrix (Fin d) (Fin d) ℂ := (ρ - σ) * Sinv
  have hZZ : Z * Zᴴ = ρ * σ⁻¹ * ρ - ρ - ρ + σ := by
    have hZh : Zᴴ = Sinv * (ρ - σ) := by
      simp [Z, conjTranspose_mul, conjTranspose_sub, hSinv_herm.eq, hρ_herm.eq, hσ_herm.eq]
    rw [hZh]
    have hmid : (ρ - σ) * Sinv * (Sinv * (ρ - σ)) = (ρ - σ) * σ⁻¹ * (ρ - σ) := by
      calc (ρ - σ) * Sinv * (Sinv * (ρ - σ))
        _ = (ρ - σ) * (Sinv * Sinv) * (ρ - σ) := by simp [Matrix.mul_assoc]
        _ = (ρ - σ) * σ⁻¹ * (ρ - σ) := by rw [hSinv2]
    change (ρ - σ) * Sinv * (Sinv * (ρ - σ)) = _
    rw [hmid]
    have hexp : (ρ - σ) * σ⁻¹ * (ρ - σ) =
        ρ * σ⁻¹ * ρ - ρ * (σ⁻¹ * σ) - (σ * σ⁻¹) * ρ + σ * (σ⁻¹ * σ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [hexp, Matrix.nonsing_inv_mul σ hσ_det, Matrix.mul_nonsing_inv σ hσ_det]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have htrZ : (Matrix.trace (Z * Zᴴ)).re = petzChiSqTrace ρ σ - 1 := by
    rw [hZZ, trace_add, trace_sub, trace_sub, hρ.2, hσ.2]
    simp [petzChiSqTrace]
  have hZpsd : (Z * Zᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Z
  have hge0 : 0 ≤ (Matrix.trace (Z * Zᴴ)).re :=
    (isPSD_iff_posSemidef.mpr hZpsd).trace_re_nonneg
  refine ⟨by linarith, fun hne => ?_⟩
  have hZ_ne : Z ≠ 0 := by
    intro hZ0
    apply hne
    have hsub0 : ρ - σ = 0 := by
      calc ρ - σ = (ρ - σ) * (Sinv * S) := by
            rw [Matrix.nonsing_inv_mul S ((isUnit_iff_isUnit_det _).mp hS_pd.isUnit),
              Matrix.mul_one]
        _ = Z * S := by simp [Z, Matrix.mul_assoc]
        _ = 0 := by rw [hZ0, Matrix.zero_mul]
    exact sub_eq_zero.mp hsub0
  have htr_ne : Matrix.trace (Z * Zᴴ) ≠ 0 := by
    intro h0
    rw [Matrix.trace_mul_comm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h0
    exact hZ_ne h0
  have him0 : (Matrix.trace (Z * Zᴴ)).im = 0 := by
    have hh : (Z * Zᴴ).IsHermitian := hZpsd.isHermitian
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrFun (congrFun hh.eq k) k
    simp only [conjTranspose_apply, RCLike.star_def] at hk
    have hkim := congrArg Complex.im hk
    simp only [Complex.conj_im] at hkim
    linarith
  have hre_ne : (Matrix.trace (Z * Zᴴ)).re ≠ 0 := by
    intro hr0
    apply htr_ne
    exact Complex.ext hr0 him0
  have hgt0 : 0 < (Matrix.trace (Z * Zᴴ)).re := lt_of_le_of_ne hge0 hre_ne.symm
  linarith

lemma matTensor_inv {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₘ B)⁻¹ = A⁻¹ ⊗ₘ B⁻¹ := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det _).mp hB.isUnit
  apply Matrix.inv_eq_right_inv
  rw [matTensor_mul, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_nonsing_inv B hBdet,
    matTensor_one]

lemma petzChiSqTrace_matTensor {d₁ d₂ : ℕ}
    {ρ₁ σ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ σ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ₁ : IsFaithfulState ρ₁) (hσ₁ : IsFaithfulState σ₁)
    (hρ₂ : IsFaithfulState ρ₂) (hσ₂ : IsFaithfulState σ₂) :
    petzChiSqTrace (ρ₁ ⊗ₘ ρ₂) (σ₁ ⊗ₘ σ₂) =
      petzChiSqTrace ρ₁ σ₁ * petzChiSqTrace ρ₂ σ₂ := by
  have hσ₁_pd : σ₁.PosDef := isPD_iff_posDef.mp hσ₁.1
  have hσ₂_pd : σ₂.PosDef := isPD_iff_posDef.mp hσ₂.1
  unfold petzChiSqTrace
  rw [matTensor_inv hσ₁_pd hσ₂_pd, matTensor_mul, matTensor_mul, matTensor_trace]
  have him0 : ∀ {d : ℕ} {ρ σ : Matrix (Fin d) (Fin d) ℂ},
      ρ.IsHermitian → σ.PosDef → (Matrix.trace (ρ * σ⁻¹ * ρ)).im = 0 := by
    intro d ρ σ hρ hσ
    have hh : (ρ * σ⁻¹ * ρ).IsHermitian := by
      simp [IsHermitian, conjTranspose_mul, hρ.eq, hσ.inv.isHermitian.eq, Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := congrFun (congrFun hh.eq k) k
    simp only [conjTranspose_apply, RCLike.star_def] at hk
    have hkim := congrArg Complex.im hk
    simp only [Complex.conj_im] at hkim
    linarith
  rw [Complex.mul_re, him0 hρ₁.1.1 hσ₁_pd, him0 hρ₂.1.1 hσ₂_pd, mul_zero, sub_zero]

/-- Concrete `InteriorExperimentMonotone` associated with any pair `(i, j)` of hypothesis indices:
    `φ_{i,j}(X) = (Re Tr(X_i X_j⁻¹ X_i))⁻¹` on faithful quantum experiments. -/
def petzChiSquareMonotone {m : ℕ} (i j : Fin m) : InteriorExperimentMonotone m where
  Dom := fun {d} X => 0 < d ∧ IsFaithfulExperiment X
  val := fun X => (petzChiSqTrace (X i) (X j))⁻¹
  dom_unit := ⟨Nat.zero_lt_one, fun _ => isFaithfulState_one_fin1⟩
  val_unit := by
    simp [petzChiSqTrace, Matrix.trace]
  dom_faithful := fun hd hC => ⟨hd, hC⟩
  val_pos_of_faithful := fun _ hC => by
    have h1 := (one_le_petzChiSqTrace (hC i) (hC j)).1
    exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one h1)
  dom_tensor := fun ⟨hd₁, hA⟩ ⟨hd₂, hB⟩ => ⟨Nat.mul_pos hd₁ hd₂, hA.expTensor hB⟩
  val_tensor := fun ⟨_, hA⟩ ⟨_, hB⟩ => by
    change (petzChiSqTrace ( _ ⊗ₘ _ ) ( _ ⊗ₘ _ ))⁻¹ = _
    rw [petzChiSqTrace_matTensor (hA i) (hA j) (hB i) (hB j), mul_inv]
  cptp_mono := fun ⟨_, hA⟩ ⟨_, hB⟩ ⟨Φ, hΦ⟩ => by
    have hle := petzChiSqTrace_cptp_le Φ (hA i).1.1 (isPD_iff_posDef.mp (hA j).1)
      (by rw [hΦ j]; exact isPD_iff_posDef.mp (hB j).1)
    rw [hΦ i, hΦ j] at hle
    have hB1 := (one_le_petzChiSqTrace (hB i) (hB j)).1
    exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hB1) hle

lemma petzChiSquareMonotone_isInteriorOn {m d : ℕ} (i j : Fin m)
    {X : QuantumExperiment m d} (hX : IsFaithfulExperiment X) (hne : X i ≠ X j) :
    (petzChiSquareMonotone i j).IsInteriorOn X := by
  have hd : 0 < d := (hX i).isDensityMatrix.dim_pos
  have hgt1 : 1 < petzChiSqTrace (X i) (X j) :=
    (one_le_petzChiSqTrace (hX i) (hX j)).2 hne
  refine ⟨⟨hd, hX⟩, ?_, ?_⟩
  · exact inv_pos.mpr (lt_trans zero_lt_one hgt1)
  · exact inv_lt_one_of_one_lt₀ hgt1

/-! ## 4. Block Interconversion Rate Lock Theorem -/

/-- Block repetition achievability: if `X^{⊗ q} → Y^{⊗ p}` (`p, q ≥ 1`) for valid experiments
    `X, Y`, then every strictly lower rate `0 ≤ r < p / q` is achievable without assistance! -/
theorem achievableRateExact_of_lt_block_ratio {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : IsValidExperiment X) (hY : IsValidExperiment Y)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hXY : ExactConvertible (expTensorPow X q) (expTensorPow Y p))
    {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r < (p : ℝ) / (q : ℝ)) :
    AchievableRateExact X Y r := by
  have hq_pos : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hδ : 0 < (p : ℝ) / (q : ℝ) - r := sub_pos.mpr hr_lt
  let N₀ : ℕ := ⌈(p : ℝ) / ((p : ℝ) / (q : ℝ) - r)⌉₊ + 1
  refine ⟨hr0, N₀, fun n hn => ?_⟩
  let k : ℕ := n / q
  have hqk_le : q * k ≤ n := Nat.mul_div_le n q
  have hn_lt : n < q * (k + 1) := Nat.lt_mul_div_succ n hq_pos
  have hn_lt_real : (n : ℝ) < ((k : ℝ) + 1) * (q : ℝ) := by
    have h : (n : ℝ) < (q : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hn_lt
    linarith
  have hk_gt : (n : ℝ) / (q : ℝ) - 1 < (k : ℝ) := by
    have := (div_lt_iff₀ hq_rpos).mpr hn_lt_real
    linarith
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hpk_gt : (n : ℝ) * ((p : ℝ) / (q : ℝ)) - (p : ℝ) < (p : ℝ) * (k : ℝ) := by
    have := mul_lt_mul_of_pos_left hk_gt hp_rpos
    have hrew : (p : ℝ) * ((n : ℝ) / (q : ℝ) - 1) = (n : ℝ) * ((p : ℝ) / (q : ℝ)) - (p : ℝ) := by
      ring
    linarith
  have hn_ge_ceil : (p : ℝ) / ((p : ℝ) / (q : ℝ) - r) ≤ (n : ℝ) := by
    calc (p : ℝ) / ((p : ℝ) / (q : ℝ) - r)
      _ ≤ (⌈(p : ℝ) / ((p : ℝ) / (q : ℝ) - r)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N₀ : ℝ) := by exact_mod_cast Nat.le_succ _
      _ ≤ (n : ℝ) := by exact_mod_cast hn
  have hnr_le_pk : (n : ℝ) * r ≤ ((p * k : ℕ) : ℝ) := by
    have h1 : (p : ℝ) ≤ (n : ℝ) * ((p : ℝ) / (q : ℝ) - r) :=
      (div_le_iff₀ hδ).mp hn_ge_ceil
    rw [Nat.cast_mul]
    linarith
  have hfloor_le : ⌊(n : ℝ) * r⌋₊ ≤ p * k :=
    Nat.floor_le_of_le hnr_le_pk
  exact (exactConvertible_discard_tensorPow hX hqk_le).trans <|
    (exactConvertible_expTensorPow_mul_symm X q k).trans <|
      (hXY.tensorPow k).trans <|
        (exactConvertible_expTensorPow_mul Y p k).trans <|
          exactConvertible_discard_tensorPow hY hfloor_le

/-- Lower bound `p / q ≤ asymptoticRate X Y` whenever `X^{⊗ q} → Y^{⊗ p}` (`p, q ≥ 1`) and
    achievable rates are bounded above. -/
theorem block_ratio_le_asymptoticRate {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : IsValidExperiment X) (hY : IsValidExperiment Y)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hXY : ExactConvertible (expTensorPow X q) (expTensorPow Y p))
    (hbdd : BddAbove { r : ℝ | AchievableRateExact X Y r }) :
    (p : ℝ) / (q : ℝ) ≤ asymptoticRate X Y := by
  by_contra hlt
  push Not at hlt
  have hpq_pos : 0 < (p : ℝ) / (q : ℝ) := by
    apply div_pos
    · exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
    · exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hS_nonneg : 0 ≤ asymptoticRate X Y :=
    le_csSup hbdd (achievableRateExact_zero hX Y)
  let r_mid : ℝ := (asymptoticRate X Y + (p : ℝ) / (q : ℝ)) / 2
  have hr0 : 0 ≤ r_mid := by dsimp [r_mid]; linarith
  have hr_lt : r_mid < (p : ℝ) / (q : ℝ) := by dsimp [r_mid]; linarith
  have hr_gt : asymptoticRate X Y < r_mid := by dsimp [r_mid]; linarith
  have hach := achievableRateExact_of_lt_block_ratio hX hY hp hq hXY hr0 hr_lt
  have hle : r_mid ≤ asymptoticRate X Y := le_csSup hbdd hach
  linarith

/-- **Block Interconversion Rate Lock Theorem (with any interior monotone witness `φ`)**:
    If `p, q ≥ 1` and `X^{⊗ q} ↔ Y^{⊗ p}`, then both unassisted and same-support catalytic
    asymptotic rates are locked to `p / q` and `q / p`, with round-trip product `1`. -/
theorem block_interconversion_rate_lock_of_monotone {m d₁ d₂ : ℕ}
    (φ : InteriorExperimentMonotone m)
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X) (hYvalid : IsValidExperiment Y)
    (hXint : φ.IsInteriorOn X) (hYint : φ.IsInteriorOn Y)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hXY : ExactConvertible (expTensorPow X q) (expTensorPow Y p))
    (hYX : ExactConvertible (expTensorPow Y p) (expTensorPow X q)) :
    asymptoticRate X Y = (p : ℝ) / (q : ℝ) ∧
    asymptoticRateCatalytic X Y = (p : ℝ) / (q : ℝ) ∧
    asymptoticRate Y X = (q : ℝ) / (p : ℝ) ∧
    asymptoticRateCatalytic Y X = (q : ℝ) / (p : ℝ) ∧
    asymptoticRate X Y * asymptoticRate Y X = 1 ∧
    asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hpow_eq : (φ.val X) ^ q = (φ.val Y) ^ p := by
    have h1 := φ.cptp_mono (φ.dom_tensorPow hXint.1 q) (φ.dom_tensorPow hYint.1 p) hXY
    have h2 := φ.cptp_mono (φ.dom_tensorPow hYint.1 p) (φ.dom_tensorPow hXint.1 q) hYX
    rw [φ.val_tensorPow hXint.1 q, φ.val_tensorPow hYint.1 p] at h1 h2
    exact le_antisymm h1 h2
  have hlog_eq : (q : ℝ) * Real.log (φ.val X) = (p : ℝ) * Real.log (φ.val Y) := by
    have := congrArg Real.log hpow_eq
    rwa [Real.log_pow, Real.log_pow] at this
  have hlogX_ne : Real.log (φ.val X) ≠ 0 := ne_of_lt (Real.log_neg hXint.2.1 hXint.2.2)
  have hlogY_ne : Real.log (φ.val Y) ≠ 0 := ne_of_lt (Real.log_neg hYint.2.1 hYint.2.2)
  have hratioXY : Real.log (φ.val X) / Real.log (φ.val Y) = (p : ℝ) / (q : ℝ) := by
    rw [div_eq_div_iff hlogY_ne (ne_of_gt hq_pos)]
    linarith
  have hratioYX : Real.log (φ.val Y) / Real.log (φ.val X) = (q : ℝ) / (p : ℝ) := by
    rw [div_eq_div_iff hlogX_ne (ne_of_gt hp_pos)]
    linarith
  have hlowXY : (p : ℝ) / (q : ℝ) ≤ asymptoticRate X Y :=
    block_ratio_le_asymptoticRate hXvalid hYvalid hp hq hXY
      (φ.bddAbove_achievableExact hXint hYint)
  have hmidXY : asymptoticRate X Y ≤ asymptoticRateCatalytic X Y :=
    φ.asymptoticRate_le_catalytic hXvalid hXint hYint
  have hhighXY : asymptoticRateCatalytic X Y ≤ (p : ℝ) / (q : ℝ) := by
    rw [← hratioXY]
    exact φ.asymptoticRateCatalytic_le_log_ratio hXvalid hXint hYint
  have hlowYX : (q : ℝ) / (p : ℝ) ≤ asymptoticRate Y X :=
    block_ratio_le_asymptoticRate hYvalid hXvalid hq hp hYX
      (φ.bddAbove_achievableExact hYint hXint)
  have hmidYX : asymptoticRate Y X ≤ asymptoticRateCatalytic Y X :=
    φ.asymptoticRate_le_catalytic hYvalid hYint hXint
  have hhighYX : asymptoticRateCatalytic Y X ≤ (q : ℝ) / (p : ℝ) := by
    rw [← hratioYX]
    exact φ.asymptoticRateCatalytic_le_log_ratio hYvalid hYint hXint
  have hRXY : asymptoticRate X Y = (p : ℝ) / (q : ℝ) := le_antisymm (le_trans hmidXY hhighXY) hlowXY
  have hCXY : asymptoticRateCatalytic X Y = (p : ℝ) / (q : ℝ) :=
    le_antisymm hhighXY (le_trans hlowXY hmidXY)
  have hRYX : asymptoticRate Y X = (q : ℝ) / (p : ℝ) := le_antisymm (le_trans hmidYX hhighYX) hlowYX
  have hCYX : asymptoticRateCatalytic Y X = (q : ℝ) / (p : ℝ) :=
    le_antisymm hhighYX (le_trans hlowYX hmidYX)
  have hprod : ((p : ℝ) / (q : ℝ)) * ((q : ℝ) / (p : ℝ)) = 1 := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
  exact ⟨hRXY, hCXY, hRYX, hCYX, by rw [hRXY, hRYX, hprod], by rw [hCXY, hCYX, hprod]⟩

/-- Helper: if `X^{⊗ q} → Y^{⊗ p}` and `Y^{⊗ p} → X^{⊗ q}` (`q ≥ 1`) with `X i ≠ X j`,
    then necessarily `Y i ≠ Y j`. -/
lemma ne_of_block_interconversion {m d₁ d₂ : ℕ}
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hX : IsValidExperiment X)
    {p q : ℕ} (hq : 1 ≤ q)
    (_hXY : ExactConvertible (expTensorPow X q) (expTensorPow Y p))
    (hYX : ExactConvertible (expTensorPow Y p) (expTensorPow X q))
    {i j : Fin m} (hne : X i ≠ X j) :
    Y i ≠ Y j := by
  intro heq
  have hpowY : expTensorPow Y p i = expTensorPow Y p j := by
    simp [expTensorPow, heq]
  have hback : ExactConvertible (expTensorPow Y p) X := by
    have h1 : ExactConvertible (expTensorPow X q) (expTensorPow X 1) :=
      exactConvertible_discard_tensorPow hX hq
    have h1X : ExactConvertible (expTensorPow X 1) X := by
      show ExactConvertible ((fun _ : Fin m => (1 : Matrix (Fin 1) (Fin 1) ℂ)) ⊗ₑ X) X
      let e : Fin (1 * d₁) ≃ Fin d₁ :=
        finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin d₁) (Fin 1))
      refine ⟨CPTPMap.ofEquiv e, fun s => ?_⟩
      rw [CPTPMap.ofEquiv_apply]
      ext a b
      simp [expTensor, matTensor_apply, e, Matrix.one_apply]
    exact hYX.trans (h1.trans h1X)
  rcases hback with ⟨Ψ, hΨ⟩
  apply hne
  rw [← hΨ i, ← hΨ j, hpowY]

/-- **Unconditional Block Interconversion Rate Lock Theorem** for faithful non-trivial quantum
    statistical experiments: if `p, q ≥ 1`, `X^{⊗ q} ↔ Y^{⊗ p}`, and `X` has at least two
    distinct rows, then `asymptoticRate X Y = p / q`, `asymptoticRate Y X = q / p`,
    `asymptoticRate X Y * asymptoticRate Y X = 1` (and identically for catalytic rates). -/
theorem block_interconversion_rate_lock {m d₁ d₂ : ℕ}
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
    asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1 := by
  rcases hX_nt with ⟨i, j, hneX⟩
  have hneY : Y i ≠ Y j := ne_of_block_interconversion hX.isValid hq hXY hYX hneX
  exact block_interconversion_rate_lock_of_monotone (petzChiSquareMonotone i j)
    hX.isValid hY.isValid
    (petzChiSquareMonotone_isInteriorOn i j hX hneX)
    (petzChiSquareMonotone_isInteriorOn i j hY hneY)
    hp hq hXY hYX

/-! ## 5. Global Multiplicative Monotone Round-Trip Ratio Lock Theorem -/

/-- **Global Multiplicative Monotone Round-Trip Ratio Lock Theorem (Unassisted Rate)**:
    For any nonempty family `ℱ` of interior experiment monotones on valid experiments `X, Y`,
    if `asymptoticRate X Y * asymptoticRate Y X = 1`, then `r = asymptoticRate X Y` is the
    *unique* positive real constant satisfying `Real.log (φ.val X) = r * Real.log (φ.val Y)`
    for every `φ ∈ ℱ`. -/
theorem global_monotone_roundtrip_ratio_lock {m d₁ d₂ : ℕ}
    (ℱ : Set (InteriorExperimentMonotone m))
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X) (hYvalid : IsValidExperiment Y)
    (hℱ_ne : ℱ.Nonempty)
    (hℱ_int : ∀ φ ∈ ℱ, φ.IsInteriorOn X ∧ φ.IsInteriorOn Y)
    (hround : asymptoticRate X Y * asymptoticRate Y X = 1) :
    0 < asymptoticRate X Y ∧
    (∀ φ ∈ ℱ, Real.log (φ.val X) = asymptoticRate X Y * Real.log (φ.val Y)) ∧
    ∃! r : ℝ, 0 < r ∧ ∀ φ ∈ ℱ, Real.log (φ.val X) = r * Real.log (φ.val Y) := by
  rcases hℱ_ne with ⟨φ₀, hφ₀_mem⟩
  have h0int := hℱ_int φ₀ hφ₀_mem
  set r := asymptoticRate X Y
  set s := asymptoticRate Y X
  have hr_nonneg : 0 ≤ r := asymptoticRate_nonneg φ₀ hXvalid h0int.1 h0int.2
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul] at hround
    exact zero_ne_one hround
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg hr_ne.symm
  have hs_eq : s = r⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    exact mul_comm r s ▸ hround
  have hall : ∀ φ ∈ ℱ, Real.log (φ.val X) = r * Real.log (φ.val Y) := by
    intro φ hφ
    rcases hℱ_int φ hφ with ⟨hXi, hYi⟩
    have hlogX_neg : Real.log (φ.val X) < 0 := Real.log_neg hXi.2.1 hXi.2.2
    have hlogY_neg : Real.log (φ.val Y) < 0 := Real.log_neg hYi.2.1 hYi.2.2
    set u := Real.log (φ.val X) / Real.log (φ.val Y)
    have hu_pos : 0 < u := div_pos_of_neg_of_neg hlogX_neg hlogY_neg
    have hru : r ≤ u := φ.asymptoticRate_le_log_ratio hXvalid hXi hYi
    have hsu : s ≤ u⁻¹ := by
      have h1 : s ≤ Real.log (φ.val Y) / Real.log (φ.val X) :=
        φ.asymptoticRate_le_log_ratio hYvalid hYi hXi
      simpa [u, inv_div] using h1
    rw [hs_eq] at hsu
    have hur : u ≤ r := (inv_le_inv₀ hr_pos hu_pos).mp hsu
    have heq : u = r := le_antisymm hur hru
    have hneY : Real.log (φ.val Y) ≠ 0 := ne_of_lt hlogY_neg
    exact (div_eq_iff hneY).mp heq
  refine ⟨hr_pos, hall, ⟨r, ⟨hr_pos, hall⟩, ?_⟩⟩
  rintro r' ⟨_, hall'⟩
  have h1 := hall φ₀ hφ₀_mem
  have h2 := hall' φ₀ hφ₀_mem
  have hlogY0_ne : Real.log (φ₀.val Y) ≠ 0 :=
    ne_of_lt (Real.log_neg h0int.2.2.1 h0int.2.2.2)
  exact mul_right_cancel₀ hlogY0_ne (h2.symm.trans h1)

/-- **Global Multiplicative Monotone Round-Trip Ratio Lock Theorem (Catalytic Rate)**:
    Same-support catalytic round-trip lossless condition `R_cat(X → Y) * R_cat(Y → X) = 1`
    likewise locks every `φ ∈ ℱ` to the unique ratio `r = R_cat(X → Y) > 0`. -/
theorem global_monotone_roundtrip_ratio_lock_catalytic {m d₁ d₂ : ℕ}
    (ℱ : Set (InteriorExperimentMonotone m))
    {X : QuantumExperiment m d₁} {Y : QuantumExperiment m d₂}
    (hXvalid : IsValidExperiment X) (hYvalid : IsValidExperiment Y)
    (hℱ_ne : ℱ.Nonempty)
    (hℱ_int : ∀ φ ∈ ℱ, φ.IsInteriorOn X ∧ φ.IsInteriorOn Y)
    (hround : asymptoticRateCatalytic X Y * asymptoticRateCatalytic Y X = 1) :
    0 < asymptoticRateCatalytic X Y ∧
    (∀ φ ∈ ℱ, Real.log (φ.val X) = asymptoticRateCatalytic X Y * Real.log (φ.val Y)) ∧
    ∃! r : ℝ, 0 < r ∧ ∀ φ ∈ ℱ, Real.log (φ.val X) = r * Real.log (φ.val Y) := by
  rcases hℱ_ne with ⟨φ₀, hφ₀_mem⟩
  have h0int := hℱ_int φ₀ hφ₀_mem
  set r := asymptoticRateCatalytic X Y
  set s := asymptoticRateCatalytic Y X
  have hr_nonneg : 0 ≤ r := asymptoticRateCatalytic_nonneg φ₀ hXvalid h0int.1 h0int.2
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul] at hround
    exact zero_ne_one hround
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg hr_ne.symm
  have hs_eq : s = r⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    exact mul_comm r s ▸ hround
  have hall : ∀ φ ∈ ℱ, Real.log (φ.val X) = r * Real.log (φ.val Y) := by
    intro φ hφ
    rcases hℱ_int φ hφ with ⟨hXi, hYi⟩
    have hlogX_neg : Real.log (φ.val X) < 0 := Real.log_neg hXi.2.1 hXi.2.2
    have hlogY_neg : Real.log (φ.val Y) < 0 := Real.log_neg hYi.2.1 hYi.2.2
    set u := Real.log (φ.val X) / Real.log (φ.val Y)
    have hu_pos : 0 < u := div_pos_of_neg_of_neg hlogX_neg hlogY_neg
    have hru : r ≤ u := φ.asymptoticRateCatalytic_le_log_ratio hXvalid hXi hYi
    have hsu : s ≤ u⁻¹ := by
      have h1 : s ≤ Real.log (φ.val Y) / Real.log (φ.val X) :=
        φ.asymptoticRateCatalytic_le_log_ratio hYvalid hYi hXi
      simpa [u, inv_div] using h1
    rw [hs_eq] at hsu
    have hur : u ≤ r := (inv_le_inv₀ hr_pos hu_pos).mp hsu
    have heq : u = r := le_antisymm hur hru
    have hneY : Real.log (φ.val Y) ≠ 0 := ne_of_lt hlogY_neg
    exact (div_eq_iff hneY).mp heq
  refine ⟨hr_pos, hall, ⟨r, ⟨hr_pos, hall⟩, ?_⟩⟩
  rintro r' ⟨_, hall'⟩
  have h1 := hall φ₀ hφ₀_mem
  have h2 := hall' φ₀ hφ₀_mem
  have hlogY0_ne : Real.log (φ₀.val Y) ≠ 0 :=
    ne_of_lt (Real.log_neg h0int.2.2.1 h0int.2.2.2)
  exact mul_right_cancel₀ hlogY0_ne (h2.symm.trans h1)

end QuantumReversibility
