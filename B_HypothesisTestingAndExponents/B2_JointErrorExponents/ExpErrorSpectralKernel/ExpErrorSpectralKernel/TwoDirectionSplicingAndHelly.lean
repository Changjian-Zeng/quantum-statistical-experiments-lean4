module

public import ExpErrorSpectralKernel.DualPostProcessing
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Decohered Spectral-Truncation Two-Direction Splicing and Finite-Dimensional Convex Refutation

This module formalizes two structural theorems governing independent directional optimization and
within-direction multi-test coordination for finite-dimensional quantum statistical experiments:

1. **Decohered Spectral-Truncation Two-Direction Splicing Theorem**:
   - On a `D`-dimensional common orthogonal spectral basis (`Δ_D`), given target distributions
     `P_0, P_1 ∈ Δ_D`, uniform center `Ω = (1 / D) 𝟏`, smoothed states `W_i = (1 - t_i) P_i + t_i Ω`
     with `t_i = 2 D δ_i ∈ (0, 1/2]`, and a probability distribution `A ∈ Δ_D` satisfying
     `(1/2) ‖A - P_0‖₁ ≤ δ_0`, let `B = W_1`, `E = t_0 Ω`, `Z = min(E, A + B)`, `z = ∑ Z ≤ t_0`,
     and define the common spliced output pair
     `V_0 = (1 - z) A + Z`, `V_1 = B`.
   - Proves:
     (i) `V_0, V_1` are valid full-rank probability distributions (and induce a faithful quantum
         experiment `diagSplicedExperiment` on `Matrix (Fin D) (Fin D) ℂ`);
     (ii) `(1/2) ‖V_0 - P_0‖₁ ≤ (1 + 2 D) δ_0` and `(1/2) ‖V_1 - P_1‖₁ ≤ 2 D δ_1`;
     (iii) Under the threshold partition `H = {A + B ≥ E}` and `L = Hᶜ`, the pointwise domination
         `(W_0)_H + B_L ≤ (2 D + 4) V_0` (as well as Loewner matrix domination) holds everywhere,
         with controlled low-region masses `∑_L B ≤ t_0` and `∑_L W_0 ≤ 3 t_0`.

2. **Finite-Dimensional `d_*`-Term Convex Violation Linear Separation Refutation Theorem**:
   - For any nonempty compact convex set `𝒦 ⊆ ℝ^m` and any family `{f_φ}_{φ ∈ ℱ}` of continuous
     convex violation functions on `𝒦`, uses Helly's theorem (via Radon/Carathéodory dimension
     reduction) together with geometric Hahn–Banach compact-closed separation to prove that
     `(¬ ∃ A ∈ 𝒦, ∀ φ ∈ ℱ, f_φ(A) ≤ 0)` holds **if and only if** there exist `k ≤ m + 1`
     indices `φ_1, ..., φ_k ∈ ℱ`, simplex weights `w ∈ Δ_k`, a strictly positive lower bound
     `c > 0`, and a supporting affine lower bound `a : ℝ^m →ᵃ[ℝ] ℝ` satisfying
     `∀ A ∈ 𝒦, a(A) ≤ ∑_{l=1}^k w_l f_{φ_l}(A)` and `∀ A ∈ 𝒦, c ≤ a(A)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ExpErrorSpectralKernel

open Matrix BigOperators Set Finset

/-! ## 1. Decohered Spectral-Truncation Two-Direction Splicing Theorem -/

/-- A probability distribution on `Fin D`: nonnegative coordinates summing to `1`. -/
def IsProbDist (D : ℕ) (p : Fin D → ℝ) : Prop :=
  (∀ k : Fin D, 0 ≤ p k) ∧ ∑ k : Fin D, p k = 1

/-- A full-rank (strictly positive) probability distribution on `Fin D`. -/
def IsFullRankDist (D : ℕ) (p : Fin D → ℝ) : Prop :=
  (∀ k : Fin D, 0 < p k) ∧ ∑ k : Fin D, p k = 1

lemma IsFullRankDist.isProbDist {D : ℕ} {p : Fin D → ℝ} (hp : IsFullRankDist D p) :
    IsProbDist D p :=
  ⟨fun k => le_of_lt (hp.1 k), hp.2⟩

/-- Half `ℓ₁` (total variation) distance `(1 / 2) ∑_k |p_k - q_k|` on `Fin D → ℝ`. -/
def halfL1Dist {D : ℕ} (p q : Fin D → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin D, |p k - q k|

/-- Uniform center distribution `Ω_k = 1 / D` on `Fin D`. -/
def uniformDist (D : ℕ) : Fin D → ℝ :=
  fun _ => 1 / (D : ℝ)

lemma uniformDist_isFullRank {D : ℕ} (hD : 0 < D) :
    IsFullRankDist D (uniformDist D) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  refine ⟨fun _ => div_pos one_pos hD_pos, ?_⟩
  simp [uniformDist, div_eq_mul_inv, mul_inv_cancel₀ (ne_of_gt hD_pos)]

/-- Depolarization-smoothed distribution `W = (1 - t) P + t Ω`. -/
def smoothedDist {D : ℕ} (P : Fin D → ℝ) (t : ℝ) : Fin D → ℝ :=
  fun k => (1 - t) * P k + t * uniformDist D k

lemma smoothedDist_isFullRank {D : ℕ} (hD : 0 < D) {P : Fin D → ℝ} (hP : IsProbDist D P)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsFullRankDist D (smoothedDist P t) := by
  have hΩ := uniformDist_isFullRank hD
  refine ⟨fun k => ?_, ?_⟩
  · unfold smoothedDist
    have h1 : 0 ≤ (1 - t) * P k := mul_nonneg (by linarith) (hP.1 k)
    have h2 : 0 < t * uniformDist D k := mul_pos ht0 (hΩ.1 k)
    linarith
  · unfold smoothedDist
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP.2, hΩ.2]
    ring

/-- Threshold vector `E = t_0 Ω` with `t_0 = 2 D δ_0`. -/
def splicingThreshold (D : ℕ) (δ₀ : ℝ) : Fin D → ℝ :=
  fun k => (2 * (D : ℝ) * δ₀) * uniformDist D k

lemma splicingThreshold_apply_eq {D : ℕ} (hD : 0 < D) (δ₀ : ℝ) (k : Fin D) :
    splicingThreshold D δ₀ k = 2 * δ₀ := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD)
  unfold splicingThreshold uniformDist
  field_simp [hD_ne]

/-- Pointwise truncated supply `Z = min(E, A + B)` where `B = W_1 = (1 - t_1) P_1 + t_1 Ω`. -/
def splicingTrunc {D : ℕ} (P₁ A : Fin D → ℝ) (δ₀ δ₁ : ℝ) : Fin D → ℝ :=
  fun k => min (splicingThreshold D δ₀ k) (A k + smoothedDist P₁ (2 * (D : ℝ) * δ₁) k)

/-- Total truncated supply mass `z = ∑_k Z_k`. -/
def splicingTruncMass {D : ℕ} (P₁ A : Fin D → ℝ) (δ₀ δ₁ : ℝ) : ℝ :=
  ∑ k : Fin D, splicingTrunc P₁ A δ₀ δ₁ k

/-- Spliced first output distribution `V_0 = (1 - z) A + Z`. -/
def splicedFirstDist {D : ℕ} (P₁ A : Fin D → ℝ) (δ₀ δ₁ : ℝ) : Fin D → ℝ :=
  let z := splicingTruncMass P₁ A δ₀ δ₁
  fun k => (1 - z) * A k + splicingTrunc P₁ A δ₀ δ₁ k

/-- Spliced second output distribution `V_1 = B = W_1`. -/
def splicedSecondDist {D : ℕ} (P₁ : Fin D → ℝ) (δ₁ : ℝ) : Fin D → ℝ :=
  smoothedDist P₁ (2 * (D : ℝ) * δ₁)

/-- High-ratio region `H = {k : Fin D | E_k ≤ A_k + B_k}`. -/
def highRegion {D : ℕ} (P₁ A : Fin D → ℝ) (δ₀ δ₁ : ℝ) : Finset (Fin D) :=
  Finset.univ.filter fun k =>
    splicingThreshold D δ₀ k ≤ A k + smoothedDist P₁ (2 * (D : ℝ) * δ₁) k

/-- Complementary low-ratio region `L = Hᶜ = {k : Fin D | A_k + B_k < E_k}`. -/
def lowRegion {D : ℕ} (P₁ A : Fin D → ℝ) (δ₀ δ₁ : ℝ) : Finset (Fin D) :=
  (highRegion P₁ A δ₀ δ₁)ᶜ

/-- Coordinate projection `X_S` onto a subset `S ⊆ Fin D`. -/
def restrictRegion {D : ℕ} (S : Finset (Fin D)) (X : Fin D → ℝ) : Fin D → ℝ :=
  fun k => if k ∈ S then X k else 0

/-- Diagonal embedding of a probability distribution on `Fin D` as a `D × D` complex matrix. -/
def diagMatrixOfDist {D : ℕ} (p : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  diagonal (fun k => (p k : ℂ))

lemma diagMatrixOfDist_isFaithfulState {D : ℕ} {p : Fin D → ℝ} (hp : IsFullRankDist D p) :
    IsFaithfulState (diagMatrixOfDist p) := by
  refine ⟨isPD_diagonal_real hp.1, ?_⟩
  rw [diagMatrixOfDist, Matrix.trace_diagonal]
  exact_mod_cast hp.2

/-- Total-variation positive-part identity for probability distributions:
    if `∑ p = ∑ q = 1`, then `∑_k max(q_k - p_k, 0) = (1 / 2) ∑_k |p_k - q_k|`. -/
lemma sum_posPart_sub_eq_halfL1Dist {D : ℕ} {p q : Fin D → ℝ}
    (hp : IsProbDist D p) (hq : IsProbDist D q) :
    ∑ k : Fin D, max (q k - p k) 0 = halfL1Dist p q := by
  have hzero : ∑ k : Fin D, (q k - p k) = 0 := by
    rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
  have hpt : ∀ k : Fin D, |p k - q k| = 2 * max (q k - p k) 0 - (q k - p k) := by
    intro k
    rw [abs_sub_comm]
    by_cases h : 0 ≤ q k - p k
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · have hlt : q k - p k < 0 := not_le.mp h
      rw [abs_of_neg hlt, max_eq_right (le_of_lt hlt)]; ring
  unfold halfL1Dist
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, sub_zero]
  ring

/-- Pointwise excess bound `P₀ k ≤ A k + (1 / 2) E k` from `(1/2) ‖A - P₀‖₁ ≤ δ₀`. -/
lemma target_le_candidate_add_half_threshold {D : ℕ} (hD : 0 < D)
    {P₀ A : Fin D → ℝ} (hP₀ : IsProbDist D P₀) (hA : IsProbDist D A)
    {δ₀ : ℝ} (hA_err : halfL1Dist A P₀ ≤ δ₀) (k : Fin D) :
    P₀ k ≤ A k + (1 / 2 : ℝ) * splicingThreshold D δ₀ k := by
  have hmax_le : max (P₀ k - A k) 0 ≤ ∑ j : Fin D, max (P₀ j - A j) 0 :=
    Finset.single_le_sum (fun j _ => le_max_right (P₀ j - A j) 0) (Finset.mem_univ k)
  rw [sum_posPart_sub_eq_halfL1Dist hA hP₀] at hmax_le
  have hsub : P₀ k - A k ≤ δ₀ := le_trans (le_max_left _ _) (le_trans hmax_le hA_err)
  rw [splicingThreshold_apply_eq hD]
  linarith

/-- **Decohered Spectral-Truncation Two-Direction Splicing Theorem**:
    Constructs the common full-rank spliced output `(V_0, V_1)` from an independent first-direction
    approximant `A` (`(1/2) ‖A - P_0‖₁ ≤ δ_0`) and the second-direction smoothed target `B = W_1`,
    proving:
    - `0 < z ≤ t_0`;
    - (i) `V_0, V_1` are valid full-rank probability distributions (and faithful quantum states);
    - (ii) `(1/2) ‖V_0 - P_0‖₁ ≤ (1 + 2 D) δ_0` and `(1/2) ‖V_1 - P_1‖₁ ≤ 2 D δ_1`;
    - (iii) Pointwise domination `(W_0)_H + B_L ≤ 2 V_0 ≤ (2 D + 4) V_0` and low-region mass
      bounds `∑_L B ≤ t_0` and `∑_L W_0 ≤ 3 t_0`. -/
theorem two_direction_spectral_splicing {D : ℕ} (hD : 0 < D)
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
    (halfL1Dist V₀ P₀ ≤ (1 + 2 * (D : ℝ)) * δ₀ ∧
      halfL1Dist V₁ P₁ ≤ 2 * (D : ℝ) * δ₁) ∧
    ((∀ k : Fin D,
        restrictRegion H W₀ k + restrictRegion L B k ≤ (2 * (D : ℝ) + 4) * V₀ k) ∧
      ∑ k ∈ L, B k ≤ t₀ ∧
      ∑ k ∈ L, W₀ k ≤ 3 * t₀) := by
  intro t₀ t₁ W₀ B z V₀ V₁ H L
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < 2 * (D : ℝ) * δ₀ := ht₀.1
    nlinarith
  have hB_full : IsFullRankDist D B :=
    smoothedDist_isFullRank hD hP₁ ht₁.1 (by linarith [ht₁.2])
  have hΩ_full : IsFullRankDist D (uniformDist D) := uniformDist_isFullRank hD
  have hE_sum : ∑ k : Fin D, splicingThreshold D δ₀ k = t₀ := by
    unfold splicingThreshold
    rw [← Finset.mul_sum, hΩ_full.2, mul_one]
  have hZ_pos : ∀ k : Fin D, 0 < splicingTrunc P₁ A δ₀ δ₁ k := by
    intro k
    unfold splicingTrunc
    rw [lt_min_iff]
    refine ⟨?_, ?_⟩
    · rw [splicingThreshold_apply_eq hD]; linarith
    · linarith [hA.1 k, hB_full.1 k]
  have hZ_le_E : ∀ k : Fin D, splicingTrunc P₁ A δ₀ δ₁ k ≤ splicingThreshold D δ₀ k :=
    fun k => min_le_left _ _
  have hz_pos : 0 < z := by
    let k₀ : Fin D := ⟨0, hD⟩
    exact Finset.sum_pos' (fun k _ => le_of_lt (hZ_pos k)) ⟨k₀, Finset.mem_univ k₀, hZ_pos k₀⟩
  have hz_le_t₀ : z ≤ t₀ := by
    calc
      z = ∑ k : Fin D, splicingTrunc P₁ A δ₀ δ₁ k := rfl
      _ ≤ ∑ k : Fin D, splicingThreshold D δ₀ k :=
        Finset.sum_le_sum fun k _ => hZ_le_E k
      _ = t₀ := hE_sum
  have hz_le_half : z ≤ 1 / 2 := le_trans hz_le_t₀ ht₀.2
  -- (i) V₀ and V₁ are valid full-rank probability distributions:
  have hV₀_full : IsFullRankDist D V₀ := by
    refine ⟨fun k => ?_, ?_⟩
    · dsimp [V₀, splicedFirstDist]
      have h1 : 0 ≤ (1 - z) * A k := mul_nonneg (by linarith) (hA.1 k)
      linarith [hZ_pos k]
    · dsimp [V₀, splicedFirstDist]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hA.2, mul_one]
      change (1 - z) + z = 1
      ring
  have hV₁_full : IsFullRankDist D V₁ := hB_full
  -- (ii) Half-variation error bounds for V₀ and V₁:
  have hV₀_err : halfL1Dist V₀ P₀ ≤ (1 + 2 * (D : ℝ)) * δ₀ := by
    have htri : halfL1Dist V₀ P₀ ≤ halfL1Dist V₀ A + halfL1Dist A P₀ := by
      unfold halfL1Dist
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
      have heq : V₀ k - P₀ k = (V₀ k - A k) + (A k - P₀ k) := by ring
      rw [heq]
      exact abs_add_le _ _
    have hVA : halfL1Dist V₀ A ≤ z := by
      unfold halfL1Dist
      have hbound : ∀ k : Fin D, |V₀ k - A k| ≤ splicingTrunc P₁ A δ₀ δ₁ k + z * A k := by
        intro k
        have hdiff : V₀ k - A k = splicingTrunc P₁ A δ₀ δ₁ k - z * A k := by
          dsimp [V₀, splicedFirstDist]; ring
        rw [hdiff]
        have h1 : 0 ≤ splicingTrunc P₁ A δ₀ δ₁ k := le_of_lt (hZ_pos k)
        have h2 : 0 ≤ z * A k := mul_nonneg (le_of_lt hz_pos) (hA.1 k)
        rw [abs_le]
        constructor <;> linarith
      calc
        (1 / 2 : ℝ) * ∑ k : Fin D, |V₀ k - A k|
          ≤ (1 / 2 : ℝ) * ∑ k : Fin D, (splicingTrunc P₁ A δ₀ δ₁ k + z * A k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hbound k) (by norm_num)
        _ = (1 / 2 : ℝ) * (z + z * 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hA.2]; rfl
        _ = z := by ring
    calc
      halfL1Dist V₀ P₀ ≤ halfL1Dist V₀ A + halfL1Dist A P₀ := htri
      _ ≤ z + δ₀ := add_le_add hVA hA_err
      _ ≤ t₀ + δ₀ := by linarith
      _ = (1 + 2 * (D : ℝ)) * δ₀ := by dsimp [t₀]; ring
  have hV₁_err : halfL1Dist V₁ P₁ ≤ 2 * (D : ℝ) * δ₁ := by
    unfold halfL1Dist
    have hbound : ∀ k : Fin D, |V₁ k - P₁ k| ≤ t₁ * (uniformDist D k + P₁ k) := by
      intro k
      have hdiff : V₁ k - P₁ k = t₁ * (uniformDist D k - P₁ k) := by
        dsimp [V₁, splicedSecondDist, smoothedDist, t₁]; ring
      rw [hdiff, abs_mul, abs_of_pos ht₁.1]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ht₁.1)
      rw [abs_le]
      constructor <;> linarith [le_of_lt (hΩ_full.1 k), hP₁.1 k]
    calc
      (1 / 2 : ℝ) * ∑ k : Fin D, |V₁ k - P₁ k|
        ≤ (1 / 2 : ℝ) * ∑ k : Fin D, t₁ * (uniformDist D k + P₁ k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hbound k) (by norm_num)
      _ = (1 / 2 : ℝ) * (t₁ * (1 + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hΩ_full.2, hP₁.2]
      _ = 2 * (D : ℝ) * δ₁ := by dsimp [t₁]; ring
  -- (iii) Pointwise domination and low-region mass bounds:
  have hdom : ∀ k : Fin D,
      restrictRegion H W₀ k + restrictRegion L B k ≤ (2 * (D : ℝ) + 4) * V₀ k := by
    intro k
    have h2_le : (2 : ℝ) ≤ 2 * (D : ℝ) + 4 := by linarith
    have hV₀_nn : 0 ≤ V₀ k := le_of_lt (hV₀_full.1 k)
    suffices hdom2 : restrictRegion H W₀ k + restrictRegion L B k ≤ 2 * V₀ k by
      calc
        restrictRegion H W₀ k + restrictRegion L B k ≤ 2 * V₀ k := hdom2
        _ ≤ (2 * (D : ℝ) + 4) * V₀ k := mul_le_mul_of_nonneg_right h2_le hV₀_nn
    by_cases hkH : k ∈ H
    · have hkL : k ∉ L := by
        change k ∉ Hᶜ
        exact Finset.notMem_compl.mpr hkH
      simp only [restrictRegion, hkH, hkL, ↓reduceIte, add_zero]
      have hHE : splicingThreshold D δ₀ k ≤ A k + B k := (Finset.mem_filter.mp hkH).2
      have hZk : splicingTrunc P₁ A δ₀ δ₁ k = splicingThreshold D δ₀ k :=
        min_eq_left hHE
      have hP0_le := target_le_candidate_add_half_threshold hD hP₀ hA hA_err k
      have hW0_le : W₀ k ≤ A k + (3 / 2 : ℝ) * splicingThreshold D δ₀ k := by
        dsimp [W₀, smoothedDist]
        have h1t : (1 - t₀) * P₀ k ≤ P₀ k := by
          nlinarith [ht₀.1, hP₀.1 k]
        have hEq : t₀ * uniformDist D k = splicingThreshold D δ₀ k := rfl
        linarith
      have h2V0 : A k + 2 * splicingThreshold D δ₀ k ≤ 2 * V₀ k := by
        dsimp [V₀, splicedFirstDist]
        rw [hZk]
        have h1z : (1 / 2 : ℝ) ≤ 1 - z := by linarith
        nlinarith [hA.1 k]
      have hE_nn : 0 ≤ splicingThreshold D δ₀ k := by
        rw [splicingThreshold_apply_eq hD]; linarith
      linarith
    · have hkL : k ∈ L := by
        change k ∈ Hᶜ
        exact Finset.mem_compl.mpr hkH
      simp only [restrictRegion, hkH, hkL, ↓reduceIte, zero_add]
      have hLE : A k + B k < splicingThreshold D δ₀ k :=
        not_le.mp fun hle => hkH (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)
      have hZk : splicingTrunc P₁ A δ₀ δ₁ k = A k + B k :=
        min_eq_right (le_of_lt hLE)
      dsimp [V₀, splicedFirstDist]
      rw [hZk]
      have h1z_nn : 0 ≤ (1 - z) * A k := mul_nonneg (by linarith) (hA.1 k)
      linarith [hA.1 k, le_of_lt (hB_full.1 k)]
  have hmass_B : ∑ k ∈ L, B k ≤ t₀ := by
    have hpt : ∀ k ∈ L, B k ≤ splicingThreshold D δ₀ k := by
      intro k hkL
      have hkH : k ∉ H := Finset.mem_compl.mp hkL
      have hlt : A k + B k < splicingThreshold D δ₀ k :=
        not_le.mp fun hle => hkH (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)
      linarith [hA.1 k]
    calc
      ∑ k ∈ L, B k ≤ ∑ k ∈ L, splicingThreshold D δ₀ k := Finset.sum_le_sum hpt
      _ ≤ ∑ k : Fin D, splicingThreshold D δ₀ k :=
        Finset.sum_le_univ_sum_of_nonneg fun k => by
          rw [splicingThreshold_apply_eq hD]; linarith
      _ = t₀ := hE_sum
  have hmass_W₀ : ∑ k ∈ L, W₀ k ≤ 3 * t₀ := by
    have hpt : ∀ k ∈ L, W₀ k ≤ 3 * splicingThreshold D δ₀ k := by
      intro k hkL
      have hkH : k ∉ H := Finset.mem_compl.mp hkL
      have hlt : A k + B k < splicingThreshold D δ₀ k :=
        not_le.mp fun hle => hkH (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)
      have hA_lt : A k < splicingThreshold D δ₀ k := by linarith [le_of_lt (hB_full.1 k)]
      have hP0_le := target_le_candidate_add_half_threshold hD hP₀ hA hA_err k
      dsimp [W₀, smoothedDist]
      have h1t : (1 - t₀) * P₀ k ≤ P₀ k := by nlinarith [ht₀.1, hP₀.1 k]
      have hEq : t₀ * uniformDist D k = splicingThreshold D δ₀ k := rfl
      have hE_nn : 0 ≤ splicingThreshold D δ₀ k := by
        rw [splicingThreshold_apply_eq hD]; linarith
      linarith
    calc
      ∑ k ∈ L, W₀ k ≤ ∑ k ∈ L, 3 * splicingThreshold D δ₀ k := Finset.sum_le_sum hpt
      _ ≤ ∑ k : Fin D, 3 * splicingThreshold D δ₀ k :=
        Finset.sum_le_univ_sum_of_nonneg fun k => by
          rw [splicingThreshold_apply_eq hD]; linarith
      _ = 3 * t₀ := by rw [← Finset.mul_sum, hE_sum]
  exact ⟨⟨hz_pos, hz_le_t₀⟩, ⟨hV₀_full, hV₁_full⟩, ⟨hV₀_err, hV₁_err⟩, ⟨hdom, hmass_B, hmass_W₀⟩⟩

/-- Quantum operator-order (Loewner) corollary of `two_direction_spectral_splicing` on
    `Matrix (Fin D) (Fin D) ℂ`. -/
theorem two_direction_spectral_splicing_loewner {D : ℕ} (hD : 0 < D)
    {P₀ P₁ A : Fin D → ℝ}
    (hP₀ : IsProbDist D P₀) (hP₁ : IsProbDist D P₁) (hA : IsProbDist D A)
    {δ₀ δ₁ : ℝ}
    (ht₀ : 2 * (D : ℝ) * δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (ht₁ : 2 * (D : ℝ) * δ₁ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hA_err : halfL1Dist A P₀ ≤ δ₀) :
    let W₀ := smoothedDist P₀ (2 * (D : ℝ) * δ₀)
    let B := smoothedDist P₁ (2 * (D : ℝ) * δ₁)
    let V₀ := splicedFirstDist P₁ A δ₀ δ₁
    let V₁ := splicedSecondDist P₁ δ₁
    let H := highRegion P₁ A δ₀ δ₁
    let L := lowRegion P₁ A δ₀ δ₁
    IsFaithfulExperiment (![diagMatrixOfDist V₀, diagMatrixOfDist V₁]) ∧
    (diagMatrixOfDist (restrictRegion H W₀) + diagMatrixOfDist (restrictRegion L B)) ≼ₗ
      (((2 * (D : ℝ) + 4 : ℝ) : ℂ) • diagMatrixOfDist V₀) := by
  intro W₀ B V₀ V₁ H L
  have hmain := two_direction_spectral_splicing hD hP₀ hP₁ hA ht₀ ht₁ hA_err
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact diagMatrixOfDist_isFaithfulState hmain.2.1.1
    · exact diagMatrixOfDist_isFaithfulState hmain.2.1.2
  · rw [LoewnerLE]
    have hdiag_eq :
        (((2 * (D : ℝ) + 4 : ℝ) : ℂ) • diagMatrixOfDist V₀) -
          (diagMatrixOfDist (restrictRegion H W₀) + diagMatrixOfDist (restrictRegion L B)) =
        diagonal (fun k : Fin D =>
          (((2 * (D : ℝ) + 4) * V₀ k -
            (restrictRegion H W₀ k + restrictRegion L B k) : ℝ) : ℂ)) := by
      unfold diagMatrixOfDist
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij]
    rw [hdiag_eq]
    refine isPSD_diagonal_real fun k => ?_
    linarith [hmain.2.2.2.1 k]

/-! ## 2. Finite-Dimensional `d_*`-Term Convex Violation Linear Separation Refutation Theorem -/

/-- Sublevel set `{A ∈ 𝒦 | f A ≤ 0}` of a continuous convex function on a compact convex set `𝒦`
    is itself compact and convex. -/
lemma isCompact_and_convex_sublevel {m : ℕ} {𝒦 : Set (Fin m → ℝ)}
    (hK_conv : Convex ℝ 𝒦) (hK_comp : IsCompact 𝒦)
    {f : (Fin m → ℝ) → ℝ} (hf_cont : ContinuousOn f 𝒦) (hf_conv : ConvexOn ℝ 𝒦 f) :
    Convex ℝ {A ∈ 𝒦 | f A ≤ 0} ∧ IsCompact {A ∈ 𝒦 | f A ≤ 0} := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    refine ⟨hK_conv hx.1 hy.1 ha hb hab, ?_⟩
    calc
      f (a • x + b • y) ≤ a * f x + b * f y := hf_conv.2 hx.1 hy.1 ha hb hab
      _ ≤ a * 0 + b * 0 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 0 := by ring
  · have : CompactSpace ↥𝒦 := isCompact_iff_compactSpace.mp hK_comp
    let g : ↥𝒦 → ℝ := fun x => f x.1
    have hg_cont : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf_cont
    have hclosed : IsClosed (g ⁻¹' Set.Iic 0) := isClosed_Iic.preimage hg_cont
    have hcomp_sub : IsCompact (g ⁻¹' Set.Iic 0) := hclosed.isCompact
    have himg : Subtype.val '' (g ⁻¹' Set.Iic 0) = {A ∈ 𝒦 | f A ≤ 0} := by
      ext A
      simp [g, and_comm]
    rw [← himg]
    exact hcomp_sub.image continuous_subtype_val

/-- Closedness of the epigraphical cone-sum `{y : Fin k → ℝ | ∃ A ∈ 𝒦, ∀ l, g l A ≤ y l}`
    for `k ≥ 1` continuous functions on a nonempty compact set `𝒦`. -/
lemma isClosed_epigraph_orthant {m k : ℕ} (hk : 0 < k)
    {𝒦 : Set (Fin m → ℝ)} (hK_ne : 𝒦.Nonempty) (hK_comp : IsCompact 𝒦)
    {g : Fin k → (Fin m → ℝ) → ℝ} (hg_cont : ∀ l : Fin k, ContinuousOn (g l) 𝒦) :
    IsClosed {y : Fin k → ℝ | ∃ A ∈ 𝒦, ∀ l : Fin k, g l A ≤ y l} := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let S : Set (Fin k → ℝ) := {y : Fin k → ℝ | ∃ A ∈ 𝒦, ∀ l : Fin k, g l A ≤ y l}
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro y₀ hy₀
  have hnot : ∀ A ∈ 𝒦, ∃ l : Fin k, y₀ l < g l A := by
    intro A hA
    by_contra hall
    push Not at hall
    exact hy₀ ⟨A, hA, hall⟩
  let h : (Fin m → ℝ) → ℝ := fun A =>
    Finset.univ.sup' Finset.univ_nonempty (fun l : Fin k => g l A - y₀ l)
  have hh_cont : ContinuousOn h 𝒦 := by
    have h_ind : ∀ (s : Finset (Fin k)) (hs : s.Nonempty),
        ContinuousOn (fun A => Finset.sup' s hs (fun l => g l A - y₀ l)) 𝒦 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact False.elim (Finset.not_nonempty_empty hs)
      | @insert a s _ ih =>
        intro hne_ins
        by_cases hs : s.Nonempty
        · have heq : (fun A => Finset.sup' (insert a s) hne_ins
              (fun l => g l A - y₀ l)) =
              fun A => (g a A - y₀ a) ⊔ Finset.sup' s hs (fun l => g l A - y₀ l) := by
            ext A
            exact Finset.sup'_insert hs _
          rw [heq]
          exact (ContinuousOn.sub (hg_cont a) continuousOn_const).sup (ih hs)
        · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hse
          have heq : (fun A => Finset.sup' (insert a (∅ : Finset (Fin k))) hne_ins
              (fun l => g l A - y₀ l)) = fun A => g a A - y₀ a := by
            ext A; simp
          rw [heq]
          exact ContinuousOn.sub (hg_cont a) continuousOn_const
    exact h_ind Finset.univ Finset.univ_nonempty
  obtain ⟨A_min, hA_min_mem, hA_min⟩ := hK_comp.exists_isMinOn hK_ne hh_cont
  let ε := h A_min
  have hε_pos : 0 < ε := by
    obtain ⟨l₀, hl₀⟩ := hnot A_min hA_min_mem
    have hle : g l₀ A_min - y₀ l₀ ≤ h A_min :=
      Finset.le_sup' (fun l : Fin k => g l A_min - y₀ l) (Finset.mem_univ l₀)
    linarith
  let V : Set (Fin k → ℝ) := ⋂ l : Fin k, {y : Fin k → ℝ | y l < y₀ l + ε}
  refine ⟨V, ?_, ?_, ?_⟩
  · intro y hy hS
    rcases hS with ⟨A, hA, hle⟩
    have hlt_all : ∀ l : Fin k, g l A - y₀ l < ε := by
      intro l
      have hyl : y l < y₀ l + ε := (Set.mem_iInter.mp hy) l
      linarith [hle l]
    have hsup_lt : h A < ε :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun l _ => hlt_all l
    have hmin_le : ε ≤ h A := hA_min hA
    linarith
  · exact isOpen_iInter_of_finite fun l => isOpen_lt (continuous_apply l) continuous_const
  · refine Set.mem_iInter.mpr fun l => ?_
    change y₀ l < y₀ l + ε
    linarith

/-- Convex Gordan–Fan Theorem on `𝒦`: if `k ≥ 1` continuous convex functions `g_0, ..., g_{k-1}`
    have no common nonpositive solution on a nonempty compact convex set `𝒦`, then there exists
    a probability weight `w ∈ Δ_k` such that `∑_l w_l g_l(A) > 0` for all `A ∈ 𝒦`. -/
lemma exists_simplex_weights_pos_of_no_common_nonpos {m k : ℕ} (hk : 0 < k)
    {𝒦 : Set (Fin m → ℝ)} (hK_ne : 𝒦.Nonempty) (hK_conv : Convex ℝ 𝒦) (hK_comp : IsCompact 𝒦)
    {g : Fin k → (Fin m → ℝ) → ℝ}
    (hg_cont : ∀ l : Fin k, ContinuousOn (g l) 𝒦)
    (hg_conv : ∀ l : Fin k, ConvexOn ℝ 𝒦 (g l))
    (h_infeas : ¬ ∃ A ∈ 𝒦, ∀ l : Fin k, g l A ≤ 0) :
    ∃ w : Fin k → ℝ, IsProbDist k w ∧
      ∀ A ∈ 𝒦, 0 < ∑ l : Fin k, w l * g l A := by
  let S : Set (Fin k → ℝ) := {y : Fin k → ℝ | ∃ A ∈ 𝒦, ∀ l : Fin k, g l A ≤ y l}
  have hS_conv : Convex ℝ S := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rcases hy₁ with ⟨A₁, hA₁, hle₁⟩
    rcases hy₂ with ⟨A₂, hA₂, hle₂⟩
    refine ⟨a • A₁ + b • A₂, hK_conv hA₁ hA₂ ha hb hab, fun l => ?_⟩
    calc
      g l (a • A₁ + b • A₂) ≤ a * g l A₁ + b * g l A₂ := (hg_conv l).2 hA₁ hA₂ ha hb hab
      _ ≤ a * y₁ l + b * y₂ l :=
        add_le_add (mul_le_mul_of_nonneg_left (hle₁ l) ha) (mul_le_mul_of_nonneg_left (hle₂ l) hb)
      _ = (a • y₁ + b • y₂) l := by simp [smul_eq_mul]
  have hS_closed : IsClosed S := isClosed_epigraph_orthant hk hK_ne hK_comp hg_cont
  have h0_not_mem : (0 : Fin k → ℝ) ∉ S := by
    intro h0
    rcases h0 with ⟨A, hA, hle⟩
    exact h_infeas ⟨A, hA, hle⟩
  have hdisj : Disjoint ({(0 : Fin k → ℝ)} : Set (Fin k → ℝ)) S :=
    Set.disjoint_singleton_left.mpr h0_not_mem
  obtain ⟨Λ, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed (convex_singleton (0 : Fin k → ℝ)) isCompact_singleton
      hS_conv hS_closed hdisj
  have hv_pos : 0 < v := by
    have hu0 : 0 < u := by simpa using hu 0 rfl
    linarith
  let w_raw : Fin k → ℝ := fun l => Λ (Pi.single l 1)
  have hΛ_apply : ∀ y : Fin k → ℝ, Λ y = ∑ l : Fin k, w_raw l * y l := by
    intro y
    have hy_eq : y = ∑ l : Fin k, y l • Pi.single l (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [hy_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Λ.map_smul, smul_eq_mul, mul_comm]
  obtain ⟨A₀, hA₀⟩ := hK_ne
  have hw_nonneg : ∀ l : Fin k, 0 ≤ w_raw l := by
    intro l
    by_contra hneg
    have hlt : w_raw l < 0 := not_le.mp hneg
    let base : ℝ := Λ (fun j => g j A₀)
    let t : ℝ := (|base| + v + 1) / (-w_raw l)
    have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
    let y : Fin k → ℝ := (fun j => g j A₀) + t • Pi.single l 1
    have hy_mem : y ∈ S := by
      refine ⟨A₀, hA₀, fun j => ?_⟩
      dsimp [y]
      by_cases hjl : j = l
      · subst hjl; simp [le_of_lt ht_pos]
      · simp [Pi.single_eq_of_ne hjl]
    have hΛy : v < Λ y := hv y hy_mem
    have hcalc : Λ y = base + t * w_raw l := by
      dsimp [y, base, w_raw]
      rw [map_add, Λ.map_smul, smul_eq_mul]
    have htw : t * w_raw l = -(|base| + v + 1) := by
      dsimp [t]
      have hne : w_raw l ≠ 0 := ne_of_lt hlt
      have hne' : -w_raw l ≠ 0 := neg_ne_zero.mpr hne
      calc
        (|base| + v + 1) / -w_raw l * w_raw l
          = -(((|base| + v + 1) / -w_raw l) * (-w_raw l)) := by ring
        _ = -(|base| + v + 1) := by rw [div_mul_cancel₀ _ hne']
    rw [hcalc, htw] at hΛy
    have hbase_le : base ≤ |base| := le_abs_self base
    linarith
  let W : ℝ := ∑ l : Fin k, w_raw l
  have hW_pos : 0 < W := by
    by_contra hle
    have hW0 : W = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun l _ => hw_nonneg l)
    have hall0 : ∀ l ∈ (Finset.univ : Finset (Fin k)), w_raw l = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hw_nonneg l).mp hW0
    have hy0_mem : (fun j : Fin k => g j A₀) ∈ S := ⟨A₀, hA₀, fun _ => le_rfl⟩
    have hv_lt : v < Λ (fun j => g j A₀) := hv _ hy0_mem
    rw [hΛ_apply] at hv_lt
    have hsum0 : ∑ l : Fin k, w_raw l * g l A₀ = 0 :=
      Finset.sum_eq_zero fun l hl => by rw [hall0 l hl, zero_mul]
    linarith
  let w : Fin k → ℝ := fun l => w_raw l / W
  refine ⟨w, ⟨fun l => div_nonneg (hw_nonneg l) (le_of_lt hW_pos), ?_⟩, fun A hA => ?_⟩
  · dsimp [w]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hW_pos)
  · have hy_mem : (fun l : Fin k => g l A) ∈ S := ⟨A, hA, fun _ => le_rfl⟩
    have hv_lt : v < Λ (fun l => g l A) := hv _ hy_mem
    rw [hΛ_apply] at hv_lt
    have heq : ∑ l : Fin k, w l * g l A = (∑ l : Fin k, w_raw l * g l A) / W := by
      dsimp [w]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [heq]
    exact div_pos (lt_trans hv_pos hv_lt) hW_pos

/-- Strict epigraph Hahn–Banach separation lemma: any continuous convex function `F` that is
    strictly positive on a nonempty compact convex set `𝒦 ⊆ ℝ^m` admits an affine minorant
    `a : ℝ^m →ᵃ[ℝ] ℝ` and a constant `c > 0` such that `c ≤ a(A) ≤ F(A)` for all `A ∈ 𝒦`. -/
lemma exists_pos_affine_minorant_of_pos_convexOn {m : ℕ}
    {𝒦 : Set (Fin m → ℝ)} (hK_ne : 𝒦.Nonempty) (hK_conv : Convex ℝ 𝒦) (hK_comp : IsCompact 𝒦)
    {F : (Fin m → ℝ) → ℝ} (hF_cont : ContinuousOn F 𝒦) (hF_conv : ConvexOn ℝ 𝒦 F)
    (hF_pos : ∀ A ∈ 𝒦, 0 < F A) :
    ∃ (c : ℝ) (a : (Fin m → ℝ) →ᵃ[ℝ] ℝ),
      0 < c ∧ (∀ A ∈ 𝒦, a A ≤ F A) ∧ (∀ A ∈ 𝒦, c ≤ a A) := by
  obtain ⟨A_max, hA_max_mem, hA_max⟩ := hK_comp.exists_isMaxOn hK_ne hF_cont
  let M : ℝ := F A_max
  have hM_pos : 0 < M := hF_pos A_max hA_max_mem
  let S : Set ((Fin m → ℝ) × ℝ) := 𝒦 ×ˢ ({(0 : ℝ)} : Set ℝ)
  let E : Set ((Fin m → ℝ) × ℝ) :=
    {p : (Fin m → ℝ) × ℝ | p.1 ∈ 𝒦 ∧ F p.1 ≤ p.2 ∧ p.2 ≤ M + 1}
  have hS_conv : Convex ℝ S := hK_conv.prod (convex_singleton 0)
  have hS_comp : IsCompact S := hK_comp.prod isCompact_singleton
  have hE_conv : Convex ℝ E := by
    intro p₁ hp₁ p₂ hp₂ α β hα hβ hαβ
    refine ⟨hK_conv hp₁.1 hp₂.1 hα hβ hαβ, ?_, ?_⟩
    · calc
        F (α • p₁.1 + β • p₂.1) ≤ α * F p₁.1 + β * F p₂.1 :=
          hF_conv.2 hp₁.1 hp₂.1 hα hβ hαβ
        _ ≤ α * p₁.2 + β * p₂.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁.2.1 hα) (mul_le_mul_of_nonneg_left hp₂.2.1 hβ)
    · calc
        α * p₁.2 + β * p₂.2 ≤ α * (M + 1) + β * (M + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁.2.2 hα) (mul_le_mul_of_nonneg_left hp₂.2.2 hβ)
        _ = (α + β) * (M + 1) := by ring
        _ = M + 1 := by rw [hαβ, one_mul]
  have hE_closed : IsClosed E := by
    let B : Set ((Fin m → ℝ) × ℝ) := 𝒦 ×ˢ Set.Icc (0 : ℝ) (M + 1)
    have hB_comp : IsCompact B := hK_comp.prod isCompact_Icc
    have : CompactSpace ↥B := isCompact_iff_compactSpace.mp hB_comp
    let ψ : ↥B → ℝ := fun q => F q.1.1 - q.1.2
    have hF_pull : Continuous (fun q : ↥B => F q.1.1) := by
      have hc1 : ContinuousOn (fun p : (Fin m → ℝ) × ℝ => F p.1) B :=
        hF_cont.comp continuous_fst.continuousOn (fun p hp => hp.1)
      exact continuousOn_iff_continuous_domRestrict.mp hc1
    have hψ_cont : Continuous ψ :=
      hF_pull.sub (continuous_snd.comp continuous_subtype_val)
    have hsub_closed : IsClosed (ψ ⁻¹' Set.Iic 0) := isClosed_Iic.preimage hψ_cont
    have himg_comp : IsCompact (Subtype.val '' (ψ ⁻¹' Set.Iic 0)) :=
      hsub_closed.isCompact.image continuous_subtype_val
    have himg_eq : Subtype.val '' (ψ ⁻¹' Set.Iic 0) = E := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_Iic, Subtype.exists]
      constructor
      · rintro ⟨q, hqB, hψq, rfl⟩
        exact ⟨hqB.1, by linarith, hqB.2.2⟩
      · rintro ⟨hpK, hFp, hpM⟩
        have hp0 : 0 ≤ p.2 := le_trans (le_of_lt (hF_pos p.1 hpK)) hFp
        exact ⟨p, ⟨hpK, ⟨hp0, hpM⟩⟩, by dsimp [ψ]; linarith, rfl⟩
    rw [← himg_eq]
    exact himg_comp.isClosed
  have hdisj : Disjoint S E := by
    rw [Set.disjoint_left]
    rintro ⟨A, t⟩ hS hE
    have ht0 : t = 0 := hS.2
    have hFA_pos : 0 < F A := hF_pos A hE.1
    have hFA_le : F A ≤ t := hE.2.1
    linarith
  obtain ⟨L, u, v, hu, huv, hv⟩ :=
    geometric_hahn_banach_compact_closed hS_conv hS_comp hE_conv hE_closed hdisj
  let γ : ℝ := L (0, 1)
  have hL_decomp : ∀ (A : Fin m → ℝ) (t : ℝ), L (A, t) = L (A, 0) + t * γ := by
    intro A t
    have hpair : (A, t) = (A, (0 : ℝ)) + t • ((0 : Fin m → ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hpair]
    rw [map_add, L.map_smul, smul_eq_mul]
  obtain ⟨A₀, hA₀⟩ := hK_ne
  have hA₀_memE : (A₀, F A₀) ∈ E := by
    refine ⟨hA₀, le_rfl, ?_⟩
    have hleM : F A₀ ≤ M := hA_max hA₀
    linarith
  have hγ_pos : 0 < γ := by
    have h1 : L (A₀, 0) < u := hu (A₀, 0) ⟨hA₀, rfl⟩
    have h2 : v < L (A₀, F A₀) := hv (A₀, F A₀) hA₀_memE
    rw [hL_decomp] at h2
    have h3 : 0 < F A₀ * γ := by linarith
    have hFA0 : 0 < F A₀ := hF_pos A₀ hA₀
    nlinarith
  let linPart : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    (-(γ⁻¹)) • (L.toLinearMap.comp (LinearMap.inl ℝ (Fin m → ℝ) ℝ))
  let a : (Fin m → ℝ) →ᵃ[ℝ] ℝ :=
    linPart.toAffineMap + AffineMap.const ℝ (Fin m → ℝ) (v / γ)
  have ha_apply : ∀ A : Fin m → ℝ, a A = (v - L (A, 0)) / γ := by
    intro A
    change linPart A + v / γ = (v - L (A, 0)) / γ
    dsimp [linPart]
    have hne : γ ≠ 0 := ne_of_gt hγ_pos
    field_simp [hne]
    ring
  let c : ℝ := (v - u) / γ
  refine ⟨c, a, div_pos (by linarith) hγ_pos, fun A hA => ?_, fun A hA => ?_⟩
  · rw [ha_apply]
    have hleM : F A ≤ M := hA_max hA
    have hmemE : (A, F A) ∈ E := ⟨hA, le_rfl, by dsimp; linarith⟩
    have hv_lt : v < L (A, F A) := hv (A, F A) hmemE
    rw [hL_decomp] at hv_lt
    rw [div_le_iff₀ hγ_pos]
    linarith
  · rw [ha_apply]
    have hu_gt : L (A, 0) < u := hu (A, 0) ⟨hA, rfl⟩
    dsimp [c]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hγ_pos)

/-- **`d_*`-Term Finite-Dimensional Convex Violation Linear Separation Refutation Theorem**:
    Let `𝒦 ⊆ ℝ^m` be a nonempty compact convex set and `{f_φ}_{φ ∈ ℱ}` be a family of functions
    continuous and convex on `𝒦`. Then there is NO common feasible point `A ∈ 𝒦` satisfying
    `∀ φ : ℱ, f_φ(A) ≤ 0` **if and only if** there exist:
    - a positive integer `1 ≤ k ≤ m + 1` (i.e. `k ≤ d_*` when `m = d_* - 1`),
    - a finite `k`-tuple of tests `φ_sub : Fin k → ℱ`,
    - probability simplex weights `w : Fin k → ℝ` (`IsProbDist k w`),
    - a strictly positive margin `c > 0`, and
    - an affine minorant `a : (Fin m → ℝ) →ᵃ[ℝ] ℝ` satisfying
      `∀ A ∈ 𝒦, a(A) ≤ ∑_{l=1}^k w_l f_{φ_sub l}(A)` and `∀ A ∈ 𝒦, c ≤ a(A)`. -/
theorem convex_violation_helly_linear_refutation_iff {m : ℕ} {ℱ : Type*}
    {𝒦 : Set (Fin m → ℝ)} (hK_ne : 𝒦.Nonempty) (hK_conv : Convex ℝ 𝒦) (hK_comp : IsCompact 𝒦)
    {f : ℱ → (Fin m → ℝ) → ℝ}
    (hf_cont : ∀ φ : ℱ, ContinuousOn (f φ) 𝒦)
    (hf_conv : ∀ φ : ℱ, ConvexOn ℝ 𝒦 (f φ)) :
    (¬ ∃ A ∈ 𝒦, ∀ φ : ℱ, f φ A ≤ 0) ↔
    ∃ (k : ℕ) (φ_sub : Fin k → ℱ) (w : Fin k → ℝ) (c : ℝ) (a : (Fin m → ℝ) →ᵃ[ℝ] ℝ),
      1 ≤ k ∧ k ≤ m + 1 ∧ IsProbDist k w ∧ 0 < c ∧
      (∀ A ∈ 𝒦, a A ≤ ∑ l : Fin k, w l * f (φ_sub l) A) ∧
      (∀ A ∈ 𝒦, c ≤ a A) := by
  classical
  constructor
  · intro h_no_sol
    -- Note `ℱ` must be nonempty since `𝒦` is nonempty:
    have hℱ_ne : Nonempty ℱ := by
      by_contra h_empty
      rw [not_nonempty_iff] at h_empty
      obtain ⟨A₀, hA₀⟩ := hK_ne
      exact h_no_sol ⟨A₀, hA₀, fun φ => h_empty.elim φ⟩
    obtain ⟨φ₀⟩ := hℱ_ne
    let C : ℱ → Set (Fin m → ℝ) := fun φ => {A ∈ 𝒦 | f φ A ≤ 0}
    have hC_props : ∀ φ : ℱ, Convex ℝ (C φ) ∧ IsCompact (C φ) :=
      fun φ => isCompact_and_convex_sublevel hK_conv hK_comp (hf_cont φ) (hf_conv φ)
    have h_inter_empty : ¬ (⋂ φ : ℱ, C φ).Nonempty := by
      rintro ⟨A, hA_mem⟩
      have hA_K : A ∈ 𝒦 := ((Set.mem_iInter.mp hA_mem) φ₀).1
      exact h_no_sol ⟨A, hA_K, fun φ => ((Set.mem_iInter.mp hA_mem) φ).2⟩
    have h_exists_fin : ∃ I : Finset ℱ, I.card ≤ m + 1 ∧ ¬ (⋂ φ ∈ I, C φ).Nonempty := by
      by_contra h_all_ne
      push Not at h_all_ne
      apply h_inter_empty
      apply Convex.helly_theorem_compact' (𝕜 := ℝ) (fun φ => (hC_props φ).1) (fun φ => (hC_props φ).2)
      intro I hI
      rw [Module.finrank_fin_fun ℝ] at hI
      exact h_all_ne I hI
    obtain ⟨I, hI_card, hI_empty⟩ := h_exists_fin
    have hI_ne : I.Nonempty := by
      by_contra hI_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hI_emp
      subst hI_emp
      apply hI_empty
      simp [Set.univ_nonempty]
    let k : ℕ := I.card
    have hk_pos : 0 < k := Finset.Nonempty.card_pos hI_ne
    let e : Fin k ≃ ↥I :=
      (finCongr (Fintype.card_coe I).symm).trans (Fintype.equivFin ↥I).symm
    let φ_sub : Fin k → ℱ := fun l => (e l).1
    have hsub_infeas : ¬ ∃ A ∈ 𝒦, ∀ l : Fin k, f (φ_sub l) A ≤ 0 := by
      rintro ⟨A, hA, hall⟩
      apply hI_empty
      refine ⟨A, Set.mem_iInter₂.mpr fun φ hφ => ⟨hA, ?_⟩⟩
      let idx : Fin k := e.symm ⟨φ, hφ⟩
      have heq : φ_sub idx = φ := by
        dsimp [φ_sub, idx]
        simp
      rw [← heq]
      exact hall idx
    obtain ⟨w, hw_prob, hw_pos⟩ :=
      exists_simplex_weights_pos_of_no_common_nonpos hk_pos hK_ne hK_conv hK_comp
        (fun l => hf_cont (φ_sub l)) (fun l => hf_conv (φ_sub l)) hsub_infeas
    let F : (Fin m → ℝ) → ℝ := fun A => ∑ l : Fin k, w l * f (φ_sub l) A
    have hF_cont : ContinuousOn F 𝒦 := by
      have hsum_cont : ∀ s : Finset (Fin k),
          ContinuousOn (fun A => ∑ l ∈ s, w l * f (φ_sub l) A) 𝒦 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | @insert l s hl ih =>
          have heq : (fun A => ∑ j ∈ insert l s, w j * f (φ_sub j) A) =
              fun A => w l * f (φ_sub l) A + ∑ j ∈ s, w j * f (φ_sub j) A := by
            ext A; exact Finset.sum_insert hl
          rw [heq]
          exact (continuousOn_const.mul (hf_cont (φ_sub l))).add ih
      exact hsum_cont Finset.univ
    have hF_conv : ConvexOn ℝ 𝒦 F := by
      refine ⟨hK_conv, fun x hx y hy α β hα hβ hαβ => ?_⟩
      dsimp [F]
      calc
        ∑ l : Fin k, w l * f (φ_sub l) (α • x + β • y)
          ≤ ∑ l : Fin k, w l * (α * f (φ_sub l) x + β * f (φ_sub l) y) :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left ((hf_conv (φ_sub l)).2 hx hy hα hβ hαβ) (hw_prob.1 l)
        _ = α * (∑ l : Fin k, w l * f (φ_sub l) x) + β * (∑ l : Fin k, w l * f (φ_sub l) y) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun l _ => by ring
    obtain ⟨c, a, hc_pos, ha_le, hc_le⟩ :=
      exists_pos_affine_minorant_of_pos_convexOn hK_ne hK_conv hK_comp hF_cont hF_conv hw_pos
    exact ⟨k, φ_sub, w, c, a, hk_pos, hI_card, hw_prob, hc_pos, ha_le, hc_le⟩
  · rintro ⟨k, φ_sub, w, c, a, _, _, hw_prob, hc_pos, ha_le, hc_le⟩
    rintro ⟨A, hA, hall⟩
    have hsum_nonpos : ∑ l : Fin k, w l * f (φ_sub l) A ≤ 0 :=
      Finset.sum_nonpos fun l _ => mul_nonpos_of_nonneg_of_nonpos (hw_prob.1 l) (hall (φ_sub l))
    have hc_le_a : c ≤ a A := hc_le A hA
    have ha_le_sum : a A ≤ ∑ l : Fin k, w l * f (φ_sub l) A := ha_le A hA
    linarith

/-- Trace-one Schur-algebra dimension specialization (`m = d_* - 1`, `d_* ≥ 1`):
    joint infeasibility over a `(d_* - 1)`-dimensional compact convex candidate domain is
    equivalent to a strictly positive affine refutation certificate using `k ≤ d_*` tests. -/
theorem convex_violation_schur_dim_refutation_iff {d_star : ℕ} (hd : 1 ≤ d_star) {ℱ : Type*}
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
      (∀ A ∈ 𝒦, c ≤ a A) := by
  have hsub : d_star - 1 + 1 = d_star := Nat.sub_add_cancel hd
  simpa only [hsub] using
    (convex_violation_helly_linear_refutation_iff hK_ne hK_conv hK_comp hf_cont hf_conv)

end ExpErrorSpectralKernel
