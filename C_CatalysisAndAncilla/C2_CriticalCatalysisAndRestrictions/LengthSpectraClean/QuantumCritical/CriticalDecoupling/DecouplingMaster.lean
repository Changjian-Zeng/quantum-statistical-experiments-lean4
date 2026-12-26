module

public import QuantumCritical.CriticalDecoupling.FourteenDimNoCatalyst
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# BinaryCatalysis Critical Yield Sequence `M(n) = n - 1` & Complete Finite-Catalyst Decoupling (`DecouplingMaster.lean`)

This module unifies fourteen-dimensional example (`FourteenDimNoCatalyst.lean`) and five-dimensional example (`FiveDimCatalytic.lean`)
into the Pillar 1 master theorem:
- **Exact All-Block Yield Sequence Identity**:
  Both explicit full-rank two-sided irreducible quantum statistical experiment pairs
  `(X5, Y5)` (dimension `5`) and `(X14, Y14)` (dimension `14`) share the **exact same optimal
  unassisted block-yield sequence** `M(n) = n - 1` for EVERY `n ≥ 1` (and hence the exact same
  asymptotic conversion rate `R = lim_{n → ∞} (n - 1) / n = 1`);
- **Complete Finite-Catalyst Decoupling**:
  `(X5, Y5)` is **activated at every block length `n ≥ 1`** by a single 2-dimensional classical
  bit catalyst `K2`, whereas `(X14, Y14)` **cannot be activated at any block length `n ≥ 1`** by
  **any** finite-dimensional faithful quantum catalyst `K`!

Consequently, the entire finite-block exact unassisted yield sequence `{M(n)}_{n ≥ 1}` of
irreducible full-rank quantum experiments is **logically insufficient to decide** finite-dimensional
catalytic activatability.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Filter Topology

/-- Asymptotic yield rate `lim_{n → ∞} ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1` of the critical
    deficit-one sequence `M(n) = n - 1`. -/
theorem tendsto_critical_yield_rate_one :
    Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (1 : ℝ)) := by
  have hrew : ∀ᶠ n : ℕ in atTop, (((n - 1 : ℕ) : ℝ) / (n : ℝ)) = 1 - 1 / (n : ℝ) := by
    filter_upwards [ eventually_ge_atTop 1 ] with n hn
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn_pos]
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using hsub

/-- **Pillar 1 Master Theorem (`BinaryCatalysis` Critical Yield Sequence & Complete Finite-Catalyst Decoupling)**:
    There exist two explicit pairs of faithful (full-rank), noncommuting, two-sided irreducible
    quantum statistical experiments — `(X5, Y5)` on `ℂ^5` and `(X14, Y14)` on `ℂ^{14}` — such that:
    1. **Two-Sided Faithfulness & Irreducibility**:
       `X5, Y5, X14, Y14` are all faithful, genuinely quantum (noncommuting), and irreducible
       (each has trivial joint commutant `ℂ • I`);
    2. **Identical Exact All-Block Yield Function `M(n) = n - 1` (`∀ n ≥ 1`) & Rate `R = 1`**:
       For EVERY block length `n ≥ 1`, both `(X5, Y5)` and `(X14, Y14)` have exact optimal
       unassisted block yield `M(n) = n - 1`, with asymptotic conversion rate `(n - 1) / n → 1`;
    3. **1-Bit Classical Catalytic Activation of `(X5, Y5)` at All Block Lengths**:
       There exists an explicit 2-dimensional faithful classical (commuting) catalyst `K2` such that
       `(X5^{⊗ n} ⊗ₑ K2) → (Y5^{⊗ n} ⊗ₑ K2)` holds via an explicit physical `CPTPMap` for EVERY `n ≥ 1`
       (in particular `FaithfulCatalyticConvertible (X5^{⊗ n}) (Y5^{⊗ n})` holds for all `n ≥ 1`);
    4. **Universal Finite-Dimensional Faithful Quantum Catalytic Impossibility for `(X14, Y14)`**:
       For EVERY block length `n ≥ 1` and ANY finite-dimensional faithful quantum catalyst
       `K : Experiment 2 d_k` (`0 < d_k`, `IsFaithfulExperiment K`),
       `¬ CatalyticConvertibleWith (X14^{⊗ n}) (Y14^{⊗ n}) K`
       (i.e. `¬ FaithfulCatalyticConvertible (X14^{⊗ n}) (Y14^{⊗ n})`). -/
theorem binaryCat_critical_yield_catalytic_decoupling_master :
    -- (1) Two-sided faithfulness, noncommutativity, and irreducibility of both pairs
    (IsFaithfulExperiment X5 ∧ IsFaithfulExperiment Y5 ∧
      (X5 0 * X5 1 ≠ X5 1 * X5 0 ∧ Y5 0 * Y5 1 ≠ Y5 1 * Y5 0) ∧
      IsIrreducibleExperiment X5 ∧ IsIrreducibleExperiment Y5) ∧
    (IsFaithfulExperiment X14 ∧ IsFaithfulExperiment Y14 ∧
      (X14 0 * X14 1 ≠ X14 1 * X14 0 ∧ Y14 0 * Y14 1 ≠ Y14 1 * Y14 0) ∧
      IsIrreducibleExperiment X14 ∧ IsIrreducibleExperiment Y14) ∧
    -- (2) Identical exact optimal unassisted yield sequence `M(n) = n - 1` (`∀ n ≥ 1`) & rate `R = 1`
    (∀ n : ℕ, 1 ≤ n → IsExactMaxYield X5 Y5 n (n - 1) ∧ IsExactMaxYield X14 Y14 n (n - 1)) ∧
    Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 (1 : ℝ)) ∧
    -- (3) `(X5, Y5)` is activated at every block length by the 2D classical bit catalyst `K2`
    (IsFaithfulExperiment K2 ∧ K2 0 * K2 1 = K2 1 * K2 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        CatalyticConvertibleWith (expTensorPow X5 n) (expTensorPow Y5 n) K2 ∧
        FaithfulCatalyticConvertible (expTensorPow X5 n) (expTensorPow Y5 n)) ∧
    -- (4) `(X14, Y14)` cannot be activated at ANY block length by ANY finite-dimensional faithful quantum catalyst
    (∀ n : ℕ, 1 ≤ n →
      ¬ FaithfulCatalyticConvertible (expTensorPow X14 n) (expTensorPow Y14 n) ∧
      ∀ (d_k : ℕ) (K : Experiment 2 d_k), 0 < d_k → IsFaithfulExperiment K →
        ¬ CatalyticConvertibleWith (expTensorPow X14 n) (expTensorPow Y14 n) K) := by
  refine ⟨?_, ?_, ?_, tendsto_critical_yield_rate_one, ?_, ?_⟩
  · exact ⟨isFaithful_X5, isFaithful_Y5, noncommuting_X5_and_Y5,
      isIrreducible_X5, isIrreducible_Y5⟩
  · exact ⟨isFaithful_X14, isFaithful_Y14, noncommuting_X14_and_Y14,
      isIrreducible_X14, isIrreducible_Y14⟩
  · intro n hn
    exact ⟨exactMaxYield_X5_Y5 hn, exactMaxYield_X14_Y14 hn⟩
  · refine ⟨isFaithful_K2, K2_isClassical, fun n _ => ?_⟩
    exact ⟨all_block_catalytic_X5_Y5 n, ⟨2, K2, by norm_num, isFaithful_K2, all_block_catalytic_X5_Y5 n⟩⟩
  · intro n hn
    exact ⟨no_faithful_catalytic_X14_Y14 hn,
      fun d_k K hdk hK => no_catalytic_with_any_faithful_X14_Y14 hn K hdk hK⟩

end QuantumCritical
