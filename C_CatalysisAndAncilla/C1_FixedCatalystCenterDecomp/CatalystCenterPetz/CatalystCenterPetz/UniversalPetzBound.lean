module

public import CatalystCenterPetz.StarAlgebraBlockDecomp

/-!
# Universal Petz Quasi-Relative Entropy Upper Bound from Single-Vector Geometric Bounds

This module formalizes Pillar II-1 of the unified operator-algebraic theory of quantum statistical
experiments: any positive-semidefinite matrix-valued functional `M(P, Q)` satisfying joint unitary
covariance, direct-sum preservation, tensor multiplicativity, positive scalar homogeneity of order
`(h * s, h * (1 - s))`, and the single-vector quadratic bound

`Re ⟨v, M(P, Q) v⟩ ≤ (Re ⟨v, P v⟩)^{h s} (Re ⟨v, Q v⟩)^{h (1 - s)}` for all unit vectors `‖v‖₂ = 1`

automatically satisfies the universal Petz trace upper bound

`Φ_M(P, Q) := Re Tr(M(P, Q)^{1 / h}) ≤ Re Tr(P^s Q^{1 - s})`

across all dimensions `d` and all strictly positive definite matrices `P, Q ∈ M_d(ℂ)`, WITHOUT
assuming any prior data-processing monotonicity!

## Main Definitions & Theorems

1. **Single-Vector Geometric Bound to Hilbert–Schmidt Norm Inequality (Theorem C)**:
   - `vecQuad_bound_homog_of_unit`: homogenizes the unit-vector bound to arbitrary vectors `v ∈ ℂ^L`;
   - `hs_norm_sq_holder_of_unit_vec_bound` and `hs_norm_holder_of_unit_vec_bound`: proves
     `‖T Y^{1/2}‖_HS² ≤ ‖T A^{1/2}‖_HS^{2 h s} ‖T B^{1/2}‖_HS^{2 h (1 - s)} ‖T‖_HS^{2 (1 - h)}`
     for every matrix `T`.
2. **Quantum Neyman–Pearson / Audenaert Spectral Projection Inequality (Theorem D-1)**:
   - `nonposSpecProj`, `isOrthProj_nonposSpecProj`;
   - `quantum_neyman_pearson_audenaert_psd` and `quantum_neyman_pearson_audenaert_pd`: proves
     `Re Tr(E U) + Re Tr((1 - E) V) ≤ Re Tr(U^s V^{1 - s})` for `E = Π_{≤ 0}(U - V)` via
     `C = V + (U - V)_+` and Loewner–Heinz operator monotonicity.
3. **Telescoping Spectral Projection Grids, Multiplicity Folding, and Universal Petz Upper Bound
   (Theorem D-2)**:
   - `CircleTreeMatrixFunctional`, `petzFunctional`;
   - `single_space_grid_petz_bound`: non-nested telescoping projection difference estimate
     `T_k = E_k - E_{k+1}` combined with the Hilbert–Schmidt triangle inequality;
   - `universal_petz_upper_bound`: combines `n`-fold permutation-invariant block compression
     `compDim ≤ (n + 1)^{d²}` with `n`-th root extraction to eliminate polynomial dimension and grid
     factors, establishing `Φ_M(P, Q) ≤ Re Tr(P^s Q^{1 - s})`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace CatalystCenterPetz

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate

/-! ## 1. Elementary Weighted AM-GM and Homogeneous Vector Quadratic Bounds -/

private lemma real_log_le_sub_one {u : ℝ} (hu : 0 < u) : Real.log u ≤ u - 1 := by
  have h1 := Real.add_one_le_exp (Real.log u)
  rw [Real.exp_log hu] at h1
  linarith

/-- Two-term weighted AM-GM (Young's inequality): for `p, q > 0` with `p + q = 1` and `a, b ≥ 0`,
    `a ^ p * b ^ q ≤ p * a + q * b`. -/
lemma weighted_am_gm_two {p q a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p * b ^ q ≤ p * a + q * b := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [Real.zero_rpow (ne_of_gt hp), zero_mul]
    positivity
  · by_cases hb0 : b = 0
    · subst hb0
      rw [Real.zero_rpow (ne_of_gt hq), mul_zero]
      positivity
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      let S : ℝ := p * a + q * b
      have hS_pos : 0 < S := by dsimp only [S]; positivity
      have hu_pos : 0 < a / S := div_pos ha_pos hS_pos
      have hv_pos : 0 < b / S := div_pos hb_pos hS_pos
      have hlog : p * Real.log (a / S) + q * Real.log (b / S) ≤ 0 := by
        have h1 : p * Real.log (a / S) ≤ p * (a / S - 1) :=
          mul_le_mul_of_nonneg_left (real_log_le_sub_one hu_pos) (le_of_lt hp)
        have h2 : q * Real.log (b / S) ≤ q * (b / S - 1) :=
          mul_le_mul_of_nonneg_left (real_log_le_sub_one hv_pos) (le_of_lt hq)
        have hsum_eq : p * (a / S - 1) + q * (b / S - 1) = 0 := by
          have hdiv : (p * a + q * b) / S = 1 := div_self (ne_of_gt hS_pos)
          calc
            p * (a / S - 1) + q * (b / S - 1)
                = (p * a + q * b) / S - (p + q) := by ring
            _ = 1 - 1 := by rw [hdiv, hpq]
            _ = 0 := sub_self 1
        linarith
      have hexp_le : Real.exp (p * Real.log (a / S) + q * Real.log (b / S)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr hlog
      have hprod_div : (a / S) ^ p * (b / S) ^ q ≤ 1 := by
        rw [Real.rpow_def_of_pos hu_pos p, Real.rpow_def_of_pos hv_pos q,
            mul_comm (Real.log (a / S)) p, mul_comm (Real.log (b / S)) q, ← Real.exp_add]
        exact hexp_le
      have hS_split : S ^ p * S ^ q = S := by
        rw [← Real.rpow_add hS_pos p q, hpq, Real.rpow_one]
      calc
        a ^ p * b ^ q
            = ((a / S) * S) ^ p * ((b / S) * S) ^ q := by
              rw [div_mul_cancel₀ a (ne_of_gt hS_pos), div_mul_cancel₀ b (ne_of_gt hS_pos)]
        _ = ((a / S) ^ p * (b / S) ^ q) * (S ^ p * S ^ q) := by
              rw [Real.mul_rpow (le_of_lt hu_pos) (le_of_lt hS_pos),
                  Real.mul_rpow (le_of_lt hv_pos) (le_of_lt hS_pos)]
              ring
        _ ≤ 1 * S := by
              rw [hS_split]
              exact mul_le_mul_of_nonneg_right hprod_div (le_of_lt hS_pos)
        _ = p * a + q * b := one_mul S

/-- Three-term weighted AM-GM inequality allowing `w₃ = 0` (covering the `h = 1` boundary!):
    for `w₁ > 0`, `w₂ > 0`, `w₃ ≥ 0` with `w₁ + w₂ + w₃ = 1` and `x₁, x₂, x₃ ≥ 0`,
    `x₁ ^ w₁ * x₂ ^ w₂ * x₃ ^ w₃ ≤ w₁ * x₁ + w₂ * x₂ + w₃ * x₃`. -/
lemma weighted_am_gm_three {w₁ w₂ w₃ x₁ x₂ x₃ : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) :
    x₁ ^ w₁ * x₂ ^ w₂ * x₃ ^ w₃ ≤ w₁ * x₁ + w₂ * x₂ + w₃ * x₃ := by
  by_cases hw₃0 : w₃ = 0
  · subst hw₃0
    rw [Real.rpow_zero, mul_one, zero_mul, add_zero]
    exact weighted_am_gm_two hw₁ hw₂ (by linarith) hx₁ hx₂
  · have hw₃_pos : 0 < w₃ := lt_of_le_of_ne hw₃ (Ne.symm hw₃0)
    let u : ℝ := w₁ + w₂
    have hu_pos : 0 < u := add_pos hw₁ hw₂
    have huw₃ : u + w₃ = 1 := by dsimp only [u]; exact hsum
    have hdiv_sum : w₁ / u + w₂ / u = 1 := by
      rw [← add_div, div_self (ne_of_gt hu_pos)]
    let z : ℝ := x₁ ^ (w₁ / u) * x₂ ^ (w₂ / u)
    have hz_nn : 0 ≤ z :=
      mul_nonneg (Real.rpow_nonneg hx₁ _) (Real.rpow_nonneg hx₂ _)
    have hz_le : z ≤ (w₁ / u) * x₁ + (w₂ / u) * x₂ :=
      weighted_am_gm_two (div_pos hw₁ hu_pos) (div_pos hw₂ hu_pos) hdiv_sum hx₁ hx₂
    have hz_pow : z ^ u = x₁ ^ w₁ * x₂ ^ w₂ := by
      dsimp only [z]
      rw [Real.mul_rpow (Real.rpow_nonneg hx₁ _) (Real.rpow_nonneg hx₂ _),
          ← Real.rpow_mul hx₁, ← Real.rpow_mul hx₂,
          div_mul_cancel₀ w₁ (ne_of_gt hu_pos), div_mul_cancel₀ w₂ (ne_of_gt hu_pos)]
    calc
      x₁ ^ w₁ * x₂ ^ w₂ * x₃ ^ w₃
          = z ^ u * x₃ ^ w₃ := by rw [hz_pow]
      _ ≤ u * z + w₃ * x₃ := weighted_am_gm_two hu_pos hw₃_pos huw₃ hz_nn hx₃
      _ ≤ u * ((w₁ / u) * x₁ + (w₂ / u) * x₂) + w₃ * x₃ := by
            have hmul : u * z ≤ u * ((w₁ / u) * x₁ + (w₂ / u) * x₂) :=
              mul_le_mul_of_nonneg_left hz_le (le_of_lt hu_pos)
            linarith
      _ = w₁ * x₁ + w₂ * x₂ + w₃ * x₃ := by
            have h1 : u * ((w₁ / u) * x₁ + (w₂ / u) * x₂) =
                (u * (w₁ / u)) * x₁ + (u * (w₂ / u)) * x₂ := by ring
            rw [h1, mul_div_cancel₀ w₁ (ne_of_gt hu_pos), mul_div_cancel₀ w₂ (ne_of_gt hu_pos)]

/-- Homogenization of the unit-vector quadratic bound: if
    `Re ⟨v, Y v⟩ ≤ (Re ⟨v, A v⟩)^{h s} (Re ⟨v, B v⟩)^{h (1 - s)}` holds for all unit vectors
    `Re ⟨v, 1 v⟩ = 1`, then for EVERY vector `v ∈ ℂ^L`,
    `Re ⟨v, Y v⟩ ≤ (Re ⟨v, A v⟩)^{h s} (Re ⟨v, B v⟩)^{h (1 - s)} (Re ⟨v, 1 v⟩)^{1 - h}`. -/
lemma vecQuad_bound_homog_of_unit {L : ℕ} {s h : ℝ}
    (hs_pos : 0 < s) (hh_pos : 0 < h)
    {A B Y : Matrix (Fin L) (Fin L) ℂ}
    (hA : IsPSD A) (hB : IsPSD B)
    (hunit : ∀ v : Fin L → ℂ, (vecQuad 1 v).re = 1 →
      (vecQuad Y v).re ≤ ((vecQuad A v).re) ^ (h * s) * ((vecQuad B v).re) ^ (h * (1 - s)))
    (v : Fin L → ℂ) :
    (vecQuad Y v).re ≤
      ((vecQuad A v).re) ^ (h * s) * ((vecQuad B v).re) ^ (h * (1 - s)) *
        ((vecQuad 1 v).re) ^ (1 - h) := by
  have hhs_pos : 0 < h * s := mul_pos hh_pos hs_pos
  by_cases hv0 : v = 0
  · subst hv0
    have hq0 : ∀ M : Matrix (Fin L) (Fin L) ℂ, (vecQuad M 0).re = 0 := by
      intro M; unfold vecQuad; simp
    rw [hq0 Y, hq0 A, Real.zero_rpow (ne_of_gt hhs_pos), zero_mul, zero_mul]
  · have hN_pos : 0 < (vecQuad (1 : Matrix (Fin L) (Fin L) ℂ) v).re := (isPD_one L).2 v hv0
    let N : ℝ := (vecQuad (1 : Matrix (Fin L) (Fin L) ℂ) v).re
    let c : ℝ := (Real.sqrt N)⁻¹
    let u : Fin L → ℂ := (c : ℂ) • v
    have hq_scale : ∀ M : Matrix (Fin L) (Fin L) ℂ,
        (vecQuad M u).re = N⁻¹ * (vecQuad M v).re := by
      intro M
      dsimp only [u]
      unfold vecQuad
      rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          RCLike.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
      have hc2 : c * c = N⁻¹ := by
        dsimp only [c]
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hN_pos)]
      rw [hc2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hu_unit : (vecQuad (1 : Matrix (Fin L) (Fin L) ℂ) u).re = 1 := by
      rw [hq_scale 1]
      exact inv_mul_cancel₀ (ne_of_gt hN_pos)
    have hub := hunit u hu_unit
    rw [hq_scale Y, hq_scale A, hq_scale B] at hub
    have hA_nn : 0 ≤ (vecQuad A v).re := hA.2 v
    have hB_nn : 0 ≤ (vecQuad B v).re := hB.2 v
    have hNinv_nn : 0 ≤ N⁻¹ := inv_nonneg.mpr (le_of_lt hN_pos)
    rw [Real.mul_rpow hNinv_nn hA_nn, Real.mul_rpow hNinv_nn hB_nn] at hub
    have hmul_N := mul_le_mul_of_nonneg_left hub (le_of_lt hN_pos)
    rw [← mul_assoc N N⁻¹, mul_inv_cancel₀ (ne_of_gt hN_pos), one_mul] at hmul_N
    have hrhs_eq :
        N * ((N⁻¹ ^ (h * s) * (vecQuad A v).re ^ (h * s)) *
          (N⁻¹ ^ (h * (1 - s)) * (vecQuad B v).re ^ (h * (1 - s)))) =
        ((vecQuad A v).re ^ (h * s) * (vecQuad B v).re ^ (h * (1 - s))) *
          (N * (N⁻¹ ^ (h * s) * N⁻¹ ^ (h * (1 - s)))) := by ring
    rw [hrhs_eq] at hmul_N
    have hN_pow : N * (N⁻¹ ^ (h * s) * N⁻¹ ^ (h * (1 - s))) = N ^ (1 - h) := by
      rw [Real.inv_rpow (le_of_lt hN_pos), Real.inv_rpow (le_of_lt hN_pos),
          ← Real.rpow_neg (le_of_lt hN_pos), ← Real.rpow_neg (le_of_lt hN_pos),
          ← Real.rpow_add hN_pos]
      conv_lhs =>
        arg 1
        rw [← Real.rpow_one N]
      rw [← Real.rpow_add hN_pos]
      congr 1; ring
    rwa [hN_pow] at hmul_N

/-! ## 2. Theorem C — Single-Vector Bound to Hilbert–Schmidt Norm Inequality -/

lemma hsNormSq_mul_sqrt_eq_sum_rows {r L : ℕ} (T : Matrix (Fin r) (Fin L) ℂ)
    {X : Matrix (Fin L) (Fin L) ℂ} (hX : IsPSD X) :
    hsNormSq (T * matPosRpow X (1 / 2)) =
      ∑ a : Fin r, (vecQuad X (Tᴴ *ᵥ Pi.single a 1)).re := by
  rw [hsNormSq_mul_sqrt_eq_trace T hX]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← vecQuad_stdBasis (T * X * Tᴴ) a, vecQuad_conj T X (Pi.single a 1)]

lemma hsNormSq_eq_sum_rows {r L : ℕ} (T : Matrix (Fin r) (Fin L) ℂ) :
    hsNormSq T = ∑ a : Fin r, (vecQuad (1 : Matrix (Fin L) (Fin L) ℂ) (Tᴴ *ᵥ Pi.single a 1)).re := by
  have h1 := hsNormSq_mul_sqrt_eq_sum_rows T (isPSD_one L)
  rwa [matPosRpow_one_mat L (1 / 2), Matrix.mul_one] at h1

/-- **Theorem C (Homogeneous Vector Form, Rectangular or Square `T`)**:
    Suppose `0 < s < 1`, `0 < h ≤ 1`, and `A, B, Y ∈ M_L(ℂ)` are positive semidefinite matrices
    satisfying the homogeneous vector quadratic bound
    `Re ⟨v, Y v⟩ ≤ (Re ⟨v, A v⟩)^{h s} (Re ⟨v, B v⟩)^{h (1 - s)} (Re ⟨v, 1 v⟩)^{1 - h}`
    for all `v ∈ ℂ^L`. Then for EVERY matrix `T ∈ M_{r × L}(ℂ)`,
    `‖T Y^{1/2}‖_HS² ≤ ‖T A^{1/2}‖_HS^{2 h s} ‖T B^{1/2}‖_HS^{2 h (1 - s)} ‖T‖_HS^{2 (1 - h)}`. -/
theorem hs_norm_sq_holder_of_homog_vec_bound {r L : ℕ} {s h : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < 1) (hh_pos : 0 < h) (hh_le : h ≤ 1)
    {A B Y : Matrix (Fin L) (Fin L) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hY : IsPSD Y)
    (hhomog : ∀ v : Fin L → ℂ,
      (vecQuad Y v).re ≤
        ((vecQuad A v).re) ^ (h * s) * ((vecQuad B v).re) ^ (h * (1 - s)) *
          ((vecQuad 1 v).re) ^ (1 - h))
    (T : Matrix (Fin r) (Fin L) ℂ) :
    hsNormSq (T * matPosRpow Y (1 / 2)) ≤
      (hsNormSq (T * matPosRpow A (1 / 2))) ^ (h * s) *
      (hsNormSq (T * matPosRpow B (1 / 2))) ^ (h * (1 - s)) *
      (hsNormSq T) ^ (1 - h) := by
  let w₁ : ℝ := h * s
  let w₂ : ℝ := h * (1 - s)
  let w₃ : ℝ := 1 - h
  have hw₁ : 0 < w₁ := mul_pos hh_pos hs_pos
  have hw₂ : 0 < w₂ := mul_pos hh_pos (sub_pos.mpr hs_lt)
  have hw₃ : 0 ≤ w₃ := sub_nonneg.mpr hh_le
  have hw_sum : w₁ + w₂ + w₃ = 1 := by dsimp only [w₁, w₂, w₃]; ring
  let vOf : Fin r → (Fin L → ℂ) := fun a => Tᴴ *ᵥ Pi.single a 1
  let y : Fin r → ℝ := fun a => (vecQuad Y (vOf a)).re
  let α : Fin r → ℝ := fun a => (vecQuad A (vOf a)).re
  let β : Fin r → ℝ := fun a => (vecQuad B (vOf a)).re
  let τ : Fin r → ℝ := fun a => (vecQuad 1 (vOf a)).re
  have hy_nn : ∀ a : Fin r, 0 ≤ y a := fun a => hY.2 (vOf a)
  have hα_nn : ∀ a : Fin r, 0 ≤ α a := fun a => hA.2 (vOf a)
  have hβ_nn : ∀ a : Fin r, 0 ≤ β a := fun a => hB.2 (vOf a)
  have hτ_nn : ∀ a : Fin r, 0 ≤ τ a := fun a => (isPSD_one L).2 (vOf a)
  let SY : ℝ := ∑ a : Fin r, y a
  let SA : ℝ := ∑ a : Fin r, α a
  let SB : ℝ := ∑ a : Fin r, β a
  let ST : ℝ := ∑ a : Fin r, τ a
  rw [hsNormSq_mul_sqrt_eq_sum_rows T hY,
      hsNormSq_mul_sqrt_eq_sum_rows T hA,
      hsNormSq_mul_sqrt_eq_sum_rows T hB,
      hsNormSq_eq_sum_rows T]
  change SY ≤ SA ^ w₁ * SB ^ w₂ * ST ^ w₃
  have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun a _ => hα_nn a
  have hSB_nn : 0 ≤ SB := Finset.sum_nonneg fun a _ => hβ_nn a
  have hST_nn : 0 ≤ ST := Finset.sum_nonneg fun a _ => hτ_nn a
  by_cases hSA0 : SA = 0
  · have hallα : ∀ a : Fin r, α a = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hα_nn b)).mp hSA0 a (Finset.mem_univ a)
    have hSY_le0 : SY ≤ 0 := by
      refine Finset.sum_nonpos fun a _ => ?_
      have hb := hhomog (vOf a)
      change y a ≤ α a ^ w₁ * β a ^ w₂ * τ a ^ w₃ at hb
      rw [hallα a, Real.zero_rpow (ne_of_gt hw₁), zero_mul, zero_mul] at hb
      exact hb
    rw [hSA0, Real.zero_rpow (ne_of_gt hw₁), zero_mul, zero_mul]
    exact hSY_le0
  · by_cases hSB0 : SB = 0
    · have hallβ : ∀ a : Fin r, β a = 0 := fun a =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hβ_nn b)).mp hSB0 a (Finset.mem_univ a)
      have hSY_le0 : SY ≤ 0 := by
        refine Finset.sum_nonpos fun a _ => ?_
        have hb := hhomog (vOf a)
        change y a ≤ α a ^ w₁ * β a ^ w₂ * τ a ^ w₃ at hb
        rw [hallβ a, Real.zero_rpow (ne_of_gt hw₂), mul_zero, zero_mul] at hb
        exact hb
      rw [hSB0, Real.zero_rpow (ne_of_gt hw₂), mul_zero, zero_mul]
      exact hSY_le0
    · by_cases hST0 : ST = 0
      · have hallτ : ∀ a : Fin r, τ a = 0 := fun a =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hτ_nn b)).mp hST0 a (Finset.mem_univ a)
        have hSY_eq0 : SY = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          have hv0 : vOf a = 0 := by
            by_contra hvnz
            have hpos := (isPD_one L).2 (vOf a) hvnz
            linarith [hallτ a]
          dsimp only [y]
          rw [hv0]; unfold vecQuad; simp
        rw [hSY_eq0]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hSA_nn _) (Real.rpow_nonneg hSB_nn _))
          (Real.rpow_nonneg hST_nn _)
      · have hSA_pos : 0 < SA := lt_of_le_of_ne hSA_nn (Ne.symm hSA0)
        have hSB_pos : 0 < SB := lt_of_le_of_ne hSB_nn (Ne.symm hSB0)
        have hST_pos : 0 < ST := lt_of_le_of_ne hST_nn (Ne.symm hST0)
        let D : ℝ := SA ^ w₁ * SB ^ w₂ * ST ^ w₃
        have hD_pos : 0 < D :=
          mul_pos (mul_pos (Real.rpow_pos_of_pos hSA_pos w₁) (Real.rpow_pos_of_pos hSB_pos w₂))
            (Real.rpow_pos_of_pos hST_pos w₃)
        have hterm_le : ∀ a : Fin r,
            y a / D ≤ w₁ * (α a / SA) + w₂ * (β a / SB) + w₃ * (τ a / ST) := by
          intro a
          have hb := div_le_div_of_nonneg_right (hhomog (vOf a)) (le_of_lt hD_pos)
          have hdiv_eq : (α a ^ w₁ * β a ^ w₂ * τ a ^ w₃) / D =
              (α a / SA) ^ w₁ * (β a / SB) ^ w₂ * (τ a / ST) ^ w₃ := by
            dsimp only [D]
            rw [Real.div_rpow (hα_nn a) (le_of_lt hSA_pos),
                Real.div_rpow (hβ_nn a) (le_of_lt hSB_pos),
                Real.div_rpow (hτ_nn a) (le_of_lt hST_pos)]
            field_simp [ne_of_gt (Real.rpow_pos_of_pos hSA_pos w₁),
              ne_of_gt (Real.rpow_pos_of_pos hSB_pos w₂),
              ne_of_gt (Real.rpow_pos_of_pos hST_pos w₃)]
          calc
            y a / D ≤ (α a ^ w₁ * β a ^ w₂ * τ a ^ w₃) / D := hb
            _ = (α a / SA) ^ w₁ * (β a / SB) ^ w₂ * (τ a / ST) ^ w₃ := hdiv_eq
            _ ≤ w₁ * (α a / SA) + w₂ * (β a / SB) + w₃ * (τ a / ST) :=
                weighted_am_gm_three hw₁ hw₂ hw₃ hw_sum
                  (div_nonneg (hα_nn a) (le_of_lt hSA_pos))
                  (div_nonneg (hβ_nn a) (le_of_lt hSB_pos))
                  (div_nonneg (hτ_nn a) (le_of_lt hST_pos))
        have hsum_div : SY / D ≤ 1 := by
          calc
            SY / D = ∑ a : Fin r, (y a / D) := Finset.sum_div _ _ _
            _ ≤ ∑ a : Fin r, (w₁ * (α a / SA) + w₂ * (β a / SB) + w₃ * (τ a / ST)) :=
                Finset.sum_le_sum fun a _ => hterm_le a
            _ = w₁ * (SA / SA) + w₂ * (SB / SB) + w₃ * (ST / ST) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
                rfl
            _ = 1 := by
                rw [div_self (ne_of_gt hSA_pos), div_self (ne_of_gt hSB_pos),
                    div_self (ne_of_gt hST_pos), mul_one, mul_one, mul_one, hw_sum]
        have h1 := (div_le_iff₀ hD_pos).mp hsum_div
        rwa [one_mul] at h1

/-- **Theorem C (Squared Hilbert–Schmidt Norm Bound from Unit-Vector Geometric Bound)**:
    For `0 < s < 1`, `0 < h ≤ 1`, positive semidefinite `A, B, Y ∈ M_L(ℂ)` satisfying
    `Re ⟨v, Y v⟩ ≤ (Re ⟨v, A v⟩)^{h s} (Re ⟨v, B v⟩)^{h (1 - s)}` on all unit vectors
    `Re ⟨v, 1 v⟩ = 1`, and ANY matrix `T ∈ M_{r × L}(ℂ)`:
    `‖T Y^{1/2}‖_HS² ≤ ‖T A^{1/2}‖_HS^{2 h s} ‖T B^{1/2}‖_HS^{2 h (1 - s)} ‖T‖_HS^{2 (1 - h)}`. -/
theorem hs_norm_sq_holder_of_unit_vec_bound {r L : ℕ} {s h : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < 1) (hh_pos : 0 < h) (hh_le : h ≤ 1)
    {A B Y : Matrix (Fin L) (Fin L) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hY : IsPSD Y)
    (hunit : ∀ v : Fin L → ℂ, (vecQuad 1 v).re = 1 →
      (vecQuad Y v).re ≤ ((vecQuad A v).re) ^ (h * s) * ((vecQuad B v).re) ^ (h * (1 - s)))
    (T : Matrix (Fin r) (Fin L) ℂ) :
    hsNormSq (T * matPosRpow Y (1 / 2)) ≤
      (hsNormSq (T * matPosRpow A (1 / 2))) ^ (h * s) *
      (hsNormSq (T * matPosRpow B (1 / 2))) ^ (h * (1 - s)) *
      (hsNormSq T) ^ (1 - h) :=
  hs_norm_sq_holder_of_homog_vec_bound hs_pos hs_lt hh_pos hh_le hA hB hY
    (vecQuad_bound_homog_of_unit hs_pos hh_pos hA hB hunit) T

/-- **Theorem C (Unsquared Hilbert–Schmidt Norm Form)**:
    Under the same hypotheses as `hs_norm_sq_holder_of_unit_vec_bound`,
    `‖T Y^{1/2}‖_HS ≤ ‖T A^{1/2}‖_HS^{h s} ‖T B^{1/2}‖_HS^{h (1 - s)} ‖T‖_HS^{1 - h}`. -/
theorem hs_norm_holder_of_unit_vec_bound {r L : ℕ} {s h : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < 1) (hh_pos : 0 < h) (hh_le : h ≤ 1)
    {A B Y : Matrix (Fin L) (Fin L) ℂ}
    (hA : IsPSD A) (hB : IsPSD B) (hY : IsPSD Y)
    (hunit : ∀ v : Fin L → ℂ, (vecQuad 1 v).re = 1 →
      (vecQuad Y v).re ≤ ((vecQuad A v).re) ^ (h * s) * ((vecQuad B v).re) ^ (h * (1 - s)))
    (T : Matrix (Fin r) (Fin L) ℂ) :
    hsNorm (T * matPosRpow Y (1 / 2)) ≤
      (hsNorm (T * matPosRpow A (1 / 2))) ^ (h * s) *
      (hsNorm (T * matPosRpow B (1 / 2))) ^ (h * (1 - s)) *
      (hsNorm T) ^ (1 - h) := by
  have hsq := hs_norm_sq_holder_of_unit_vec_bound hs_pos hs_lt hh_pos hh_le hA hB hY hunit T
  have hrt := Real.sqrt_le_sqrt hsq
  have hsqrt_rpow : ∀ {u : ℝ} (hu : 0 ≤ u) (w : ℝ),
      Real.sqrt (u ^ w) = (Real.sqrt u) ^ w := by
    intro u hu w
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu, ← Real.rpow_mul hu, mul_comm]
  have hA_nn := hsNormSq_nonneg (T * matPosRpow A (1 / 2))
  have hB_nn := hsNormSq_nonneg (T * matPosRpow B (1 / 2))
  have hT_nn := hsNormSq_nonneg T
  rw [Real.sqrt_mul (mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg hB_nn _)),
      Real.sqrt_mul (Real.rpow_nonneg hA_nn _),
      hsqrt_rpow hA_nn, hsqrt_rpow hB_nn, hsqrt_rpow hT_nn] at hrt
  exact hrt

/-! ## 3. Theorem D-1 — Quantum Neyman–Pearson / Audenaert Spectral Projection Inequality -/

/-- Orthogonal projection `Π_{≤ 0}(H)` onto the nonpositive eigenspace of a Hermitian matrix `H`. -/
def nonposSpecProj {L : ℕ} {H : Matrix (Fin L) (Fin L) ℂ} (hH : H.IsHermitian) :
    Matrix (Fin L) (Fin L) ℂ :=
  matCFC hH (fun t => if t ≤ 0 then 1 else 0)

lemma isOrthProj_nonposSpecProj {L : ℕ} {H : Matrix (Fin L) (Fin L) ℂ} (hH : H.IsHermitian) :
    IsOrthProj (nonposSpecProj hH) := by
  refine ⟨isHermitian_matCFC hH _, ?_⟩
  unfold nonposSpecProj
  rw [matCFC_mul]
  congr 1; ext t; by_cases ht : t ≤ 0 <;> simp [ht]

/-- **Theorem D-1 (Quantum Neyman–Pearson / Audenaert Spectral Projection Bound, PSD Form)**:
    For ANY positive semidefinite matrices `U, V ∈ M_L(ℂ)` and any `0 < s < 1`, letting
    `E = nonposSpecProj (hU.1.sub hV.1)` be the nonpositive spectral projection of `U - V`,
    `Re Tr(E * U) + Re Tr((1 - E) * V) ≤ Re Tr(U^s * V^{1 - s})`. -/
theorem quantum_neyman_pearson_audenaert_psd {L : ℕ}
    {U V : Matrix (Fin L) (Fin L) ℂ} (hU : IsPSD U) (hV : IsPSD V)
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1) :
    let E := nonposSpecProj (hU.1.sub hV.1)
    (Matrix.trace (E * U)).re + (Matrix.trace ((1 - E) * V)).re ≤
      (Matrix.trace (matPosRpow U s * matPosRpow V (1 - s))).re := by
  let hH : (U - V).IsHermitian := hU.1.sub hV.1
  let E : Matrix (Fin L) (Fin L) ℂ := nonposSpecProj hH
  let H_pos : Matrix (Fin L) (Fin L) ℂ := matCFC hH (fun t => max t 0)
  let C : Matrix (Fin L) (Fin L) ℂ := V + H_pos
  let q : ℝ := 1 - s
  have hq_pos : 0 < q := sub_pos.mpr hs_lt
  have hs_le1 : s ≤ 1 := le_of_lt hs_lt
  have hq_le1 : q ≤ 1 := by dsimp only [q]; linarith
  have hsq : s + q = 1 := by dsimp only [q]; ring
  have hHpos_psd : IsPSD H_pos := isPSD_matCFC hH fun i => le_max_right _ _
  have hC_psd : IsPSD C := hV.add hHpos_psd
  have hV_le_C : V ≼ₗ C := by
    have hsub : C - V = H_pos := by dsimp only [C]; abel
    rw [LoewnerLE, hsub]; exact hHpos_psd
  have hU_le_C : U ≼ₗ C := by
    have hsub : C - U = H_pos - (U - V) := by dsimp only [C]; abel
    rw [LoewnerLE, hsub]
    have h1 : H_pos - (U - V) = matCFC hH (fun t => max t 0 - t) := by
      have hid : U - V = matCFC hH (fun t => t) := (matCFC_id hH).symm
      have h2 : H_pos - (U - V) = matCFC hH (fun t => max t 0) - matCFC hH (fun t => t) :=
        congrArg (H_pos - ·) hid
      rw [h2, matCFC_sub]
    rw [h1]
    exact isPSD_matCFC hH fun i => sub_nonneg.mpr (le_max_left _ _)
  -- Identity `(1 - E) * (U - V) = H_pos`!
  have h1E_UV : (1 - E) * (U - V) = H_pos := by
    have h1E : 1 - E = matCFC hH (fun t => 1 - if t ≤ 0 then 1 else 0) := by
      dsimp only [E, nonposSpecProj]
      rw [← matCFC_const_one hH, ← matCFC_sub]
    have hid : U - V = matCFC hH (fun t => t) := (matCFC_id hH).symm
    have hmul : (1 - E) * (U - V) =
        matCFC hH (fun t => 1 - if t ≤ 0 then 1 else 0) * matCFC hH (fun t => t) :=
      congrArg₂ (· * ·) h1E hid
    rw [hmul, matCFC_mul]
    dsimp only [H_pos]
    congr 1; ext t
    by_cases ht : t ≤ 0
    · simp [ht]
    · have hpos : 0 ≤ t := le_of_lt (lt_of_not_ge ht)
      simp [ht, max_eq_left hpos]
  -- Loewner–Heinz monotonicity steps on `0 < s, q ≤ 1`!
  have hUs_le_Cs : matPosRpow U s ≼ₗ matPosRpow C s :=
    loewner_matPosRpow_mono_psd hU hC_psd hU_le_C hs_pos hs_le1
  have hUq_le_Cq : matPosRpow U q ≼ₗ matPosRpow C q :=
    loewner_matPosRpow_mono_psd hU hC_psd hU_le_C hq_pos hq_le1
  have hVq_le_Cq : matPosRpow V q ≼ₗ matPosRpow C q :=
    loewner_matPosRpow_mono_psd hV hC_psd hV_le_C hq_pos hq_le1
  have hVs_le_Cs : matPosRpow V s ≼ₗ matPosRpow C s :=
    loewner_matPosRpow_mono_psd hV hC_psd hV_le_C hs_pos hs_le1
  -- Product identities `U^s * U^q = U`, `C^s * C^q = C`, `V^q * V^s = V`!
  have hU_prod : matPosRpow U s * matPosRpow U q = U := by
    rw [matPosRpow_add_of_hermitian hU.1 s q, hsq, matPosRpow_one_of_isPSD hU]
  have hC_prod : matPosRpow C s * matPosRpow C q = C := by
    rw [matPosRpow_add_of_hermitian hC_psd.1 s q, hsq, matPosRpow_one_of_isPSD hC_psd]
  have hV_prod : matPosRpow V q * matPosRpow V s = V := by
    rw [matPosRpow_add_of_hermitian hV.1 q s, add_comm q s, hsq, matPosRpow_one_of_isPSD hV]
  -- Step 1: `Re Tr(U) - Re Tr(U^s * V^q) ≤ Re Tr(U^s * (C^q - V^q))`
  have hstep1 : (Matrix.trace U).re - (Matrix.trace (matPosRpow U s * matPosRpow V q)).re ≤
      (Matrix.trace (matPosRpow U s * (matPosRpow C q - matPosRpow V q))).re := by
    have hlhs : (Matrix.trace U).re - (Matrix.trace (matPosRpow U s * matPosRpow V q)).re =
        (Matrix.trace (matPosRpow U s * (matPosRpow U q - matPosRpow V q))).re := by
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re, hU_prod]
    rw [hlhs]
    have hdiff_loew : matPosRpow U q - matPosRpow V q ≼ₗ matPosRpow C q - matPosRpow V q := by
      have hsub : (matPosRpow C q - matPosRpow V q) - (matPosRpow U q - matPosRpow V q) =
          matPosRpow C q - matPosRpow U q := by abel
      rw [LoewnerLE, hsub]; exact hUq_le_Cq
    exact trace_mul_re_le_of_loewner (isPSD_matPosRpow U s) hdiff_loew
  -- Step 2: `Re Tr(U^s * (C^q - V^q)) ≤ Re Tr(C^s * (C^q - V^q))`
  have hstep2 : (Matrix.trace (matPosRpow U s * (matPosRpow C q - matPosRpow V q))).re ≤
      (Matrix.trace (matPosRpow C s * (matPosRpow C q - matPosRpow V q))).re := by
    rw [Matrix.trace_mul_comm (matPosRpow U s) (matPosRpow C q - matPosRpow V q),
        Matrix.trace_mul_comm (matPosRpow C s) (matPosRpow C q - matPosRpow V q)]
    exact trace_mul_re_le_of_loewner hVq_le_Cq hUs_le_Cs
  -- Step 3: `Re Tr(C^s * (C^q - V^q)) ≤ Re Tr(C - V)` via `Re Tr(V) ≤ Re Tr(C^s * V^q)`!
  have hstep3 : (Matrix.trace (matPosRpow C s * (matPosRpow C q - matPosRpow V q))).re ≤
      (Matrix.trace (C - V)).re := by
    have hlhs : (Matrix.trace (matPosRpow C s * (matPosRpow C q - matPosRpow V q))).re =
        (Matrix.trace C).re - (Matrix.trace (matPosRpow C s * matPosRpow V q)).re := by
      rw [Matrix.mul_sub, trace_sub, Complex.sub_re, hC_prod]
    have hV_le_CsVq : (Matrix.trace V).re ≤
        (Matrix.trace (matPosRpow C s * matPosRpow V q)).re := by
      calc
        (Matrix.trace V).re = (Matrix.trace (matPosRpow V q * matPosRpow V s)).re := by
          rw [hV_prod]
        _ ≤ (Matrix.trace (matPosRpow V q * matPosRpow C s)).re :=
          trace_mul_re_le_of_loewner (isPSD_matPosRpow V q) hVs_le_Cs
        _ = (Matrix.trace (matPosRpow C s * matPosRpow V q)).re := by
          rw [Matrix.trace_mul_comm]
    rw [hlhs, trace_sub, Complex.sub_re]
    linarith
  -- Step 4: `Re Tr(C - V) = Re Tr(U) - Re Tr(E * U) - Re Tr((1 - E) * V)`!
  have hstep4 : (Matrix.trace (C - V)).re =
      (Matrix.trace U).re - (Matrix.trace (E * U)).re - (Matrix.trace ((1 - E) * V)).re := by
    have hCV : C - V = (1 - E) * (U - V) := by
      have h1 : C - V = H_pos := by dsimp only [C]; abel
      rw [h1, h1E_UV]
    have hexp : (1 - E) * (U - V) = U - E * U - (1 - E) * V := by
      rw [Matrix.mul_sub]
      conv_lhs => arg 1; rw [Matrix.sub_mul, Matrix.one_mul]
    rw [hCV, hexp, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re]
  change (Matrix.trace (E * U)).re + (Matrix.trace ((1 - E) * V)).re ≤
    (Matrix.trace (matPosRpow U s * matPosRpow V q)).re
  linarith

/-- **Theorem D-1 (Strictly Positive Definite Specialization)**:
    For strictly positive definite `U, V ∈ M_L(ℂ)` and `0 < s < 1`, with
    `E = nonposSpecProj (hU.1.sub hV.1)`,
    `Re Tr(E * U) + Re Tr((1 - E) * V) ≤ Re Tr(U^s * V^{1 - s})`. -/
theorem quantum_neyman_pearson_audenaert_pd {L : ℕ}
    {U V : Matrix (Fin L) (Fin L) ℂ} (hU : IsPD U) (hV : IsPD V)
    {s : ℝ} (hs_pos : 0 < s) (hs_lt : s < 1) :
    let E := nonposSpecProj (hU.1.sub hV.1)
    (Matrix.trace (E * U)).re + (Matrix.trace ((1 - E) * V)).re ≤
      (Matrix.trace (matPosRpow U s * matPosRpow V (1 - s))).re :=
  quantum_neyman_pearson_audenaert_psd hU.isPSD hV.isPSD hs_pos hs_lt

/-! ## 4. Circle-Tree Matrix Functionals, Telescoping Projection Grids, and Theorem D-2 -/

/-- Axiomatic specification of a circle-tree / matrix-mean operator functional `M(P, Q)` of
    interpolation parameter `0 < s < 1` and homogeneity degree `0 < h ≤ 1` on positive definite
    matrix pairs across all dimensions `d : ℕ` (WITHOUT assuming data-processing monotonicity!). -/
structure CircleTreeMatrixFunctional (s h : ℝ) where
  hs_pos : 0 < s
  hs_lt_one : s < 1
  hh_pos : 0 < h
  hh_le_one : h ≤ 1
  eval : ∀ {d : ℕ}, Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ
  eval_psd : ∀ {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ},
    IsPD P → IsPD Q → IsPSD (eval P Q)
  unitary_covariant : ∀ {d : ℕ} {P Q W : Matrix (Fin d) (Fin d) ℂ},
    IsPD P → IsPD Q → W * Wᴴ = 1 → Wᴴ * W = 1 →
      eval (W * P * Wᴴ) (W * Q * Wᴴ) = W * eval P Q * Wᴴ
  directSum_map : ∀ {d₁ d₂ : ℕ} {P₁ Q₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {P₂ Q₂ : Matrix (Fin d₂) (Fin d₂) ℂ},
    IsPD P₁ → IsPD Q₁ → IsPD P₂ → IsPD Q₂ →
      eval (P₁ ⊕ₘ P₂) (Q₁ ⊕ₘ Q₂) = eval P₁ Q₁ ⊕ₘ eval P₂ Q₂
  tensor_map : ∀ {d₁ d₂ : ℕ} {P₁ Q₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {P₂ Q₂ : Matrix (Fin d₂) (Fin d₂) ℂ},
    IsPD P₁ → IsPD Q₁ → IsPD P₂ → IsPD Q₂ →
      eval (P₁ ⊗ₘ P₂) (Q₁ ⊗ₘ Q₂) = eval P₁ Q₁ ⊗ₘ eval P₂ Q₂
  homog_pos : ∀ {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ} {a b : ℝ},
    IsPD P → IsPD Q → 0 < a → 0 < b →
      eval ((a : ℂ) • P) ((b : ℂ) • Q) =
        ((a ^ (h * s) * b ^ (h * (1 - s)) : ℝ) : ℂ) • eval P Q
  unit_vec_bound : ∀ {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ},
    IsPD P → IsPD Q → ∀ v : Fin d → ℂ, (vecQuad 1 v).re = 1 →
      (vecQuad (eval P Q) v).re ≤
        ((vecQuad P v).re) ^ (h * s) * ((vecQuad Q v).re) ^ (h * (1 - s))

/-- Scalar trace readout `Φ_M(P, Q) = Re Tr(M(P, Q)^{1 / h})`. -/
def petzFunctional {s h : ℝ} (M : CircleTreeMatrixFunctional s h) {d : ℕ}
    (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace (matPosRpow (M.eval P Q) (1 / h))).re

lemma petzFunctional_nonneg {s h : ℝ} (M : CircleTreeMatrixFunctional s h) {d : ℕ}
    (P Q : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ petzFunctional M P Q :=
  (isPSD_matPosRpow (M.eval P Q) (1 / h)).trace_re_nonneg

/-- For `0 < h ≤ 1` (so `1 ≤ 1 / h`) and any `IsPSD Y`, `Re Tr(Y^{1 / h}) ≤ (Re Tr Y)^{1 / h}`. -/
lemma trace_matPosRpow_inv_le_rpow_trace {L : ℕ} {Y : Matrix (Fin L) (Fin L) ℂ}
    (hY : IsPSD Y) {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1) :
    (Matrix.trace (matPosRpow Y (1 / h))).re ≤ ((Matrix.trace Y).re) ^ (1 / h) := by
  have hp_ge1 : 1 ≤ 1 / h := one_le_one_div hh_pos hh_le
  have hp_pos : 0 < 1 / h := div_pos zero_lt_one hh_pos
  have htrY : (Matrix.trace Y).re = ∑ i : Fin L, hY.1.eigenvalues i := by
    conv_lhs => rw [← matCFC_id hY.1]
    rw [matCFC_trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have htrYp : (Matrix.trace (matPosRpow Y (1 / h))).re =
      ∑ i : Fin L, (hY.1.eigenvalues i) ^ (1 / h) := by
    rw [matPosRpow_eq_matCFC hY.1, matCFC_trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_re]
    by_cases hpos : 0 < hY.1.eigenvalues i
    · simp [hpos]
    · have hz : hY.1.eigenvalues i = 0 :=
        le_antisymm (le_of_not_gt hpos) (hY.eigenvalues_nonneg i)
      rw [hz]
      simp only [lt_irrefl, ↓reduceIte]
      exact (Real.zero_rpow (ne_of_gt hp_pos)).symm
  rw [htrYp, htrY]
  let S : ℝ := ∑ i : Fin L, hY.1.eigenvalues i
  change (∑ i : Fin L, (hY.1.eigenvalues i) ^ (1 / h)) ≤ S ^ (1 / h)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => hY.eigenvalues_nonneg i
  by_cases hS0 : S = 0
  · have hall0 : ∀ i : Fin L, hY.1.eigenvalues i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hY.eigenvalues_nonneg j)).mp
        hS0 i (Finset.mem_univ i)
    rw [hS0, Real.zero_rpow (ne_of_gt hp_pos), Finset.sum_eq_zero fun i _ => by
      rw [hall0 i, Real.zero_rpow (ne_of_gt hp_pos)]]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hSp_pos : 0 < S ^ (1 / h) := Real.rpow_pos_of_pos hS_pos _
    have hdiv_le1 : (∑ i : Fin L, (hY.1.eigenvalues i) ^ (1 / h)) / S ^ (1 / h) ≤ 1 := by
      rw [Finset.sum_div]
      calc
        ∑ i : Fin L, (hY.1.eigenvalues i) ^ (1 / h) / S ^ (1 / h)
            = ∑ i : Fin L, (hY.1.eigenvalues i / S) ^ (1 / h) := by
              refine Finset.sum_congr rfl fun i _ =>
                (Real.div_rpow (hY.eigenvalues_nonneg i) (le_of_lt hS_pos) (1 / h)).symm
        _ ≤ ∑ i : Fin L, (hY.1.eigenvalues i / S) := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hu0_eq : hY.1.eigenvalues i / S = 0
              · rw [hu0_eq, Real.zero_rpow (ne_of_gt hp_pos)]
              · have hu_nn : 0 ≤ hY.1.eigenvalues i / S :=
                  div_nonneg (hY.eigenvalues_nonneg i) (le_of_lt hS_pos)
                have hu_pos : 0 < hY.1.eigenvalues i / S :=
                  lt_of_le_of_ne hu_nn (Ne.symm hu0_eq)
                have hu1 : hY.1.eigenvalues i / S ≤ 1 := by
                  rw [div_le_one hS_pos]
                  exact Finset.single_le_sum (fun j _ => hY.eigenvalues_nonneg j)
                    (Finset.mem_univ i)
                calc
                  (hY.1.eigenvalues i / S) ^ (1 / h)
                      ≤ (hY.1.eigenvalues i / S) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hp_ge1
                  _ = hY.1.eigenvalues i / S := Real.rpow_one _
        _ = S / S := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self (ne_of_gt hS_pos)
    have h1 := (div_le_iff₀ hSp_pos).mp hdiv_le1
    rwa [one_mul] at h1

/-- Trace of the product of two PSD matrices has zero imaginary part and nonnegative real part;
    when `L > 0` and both matrices are strictly positive definite (`IsPD`), the real part is `> 0`. -/
lemma trace_mul_isPD_pos_and_im_zero {L : ℕ} (hL : 0 < L)
    {X Y : Matrix (Fin L) (Fin L) ℂ} (hX : IsPD X) (hY : IsPD Y) :
    0 < (Matrix.trace (X * Y)).re ∧ (Matrix.trace (X * Y)).im = 0 := by
  let S : Matrix (Fin L) (Fin L) ℂ := matPosRpow X (1 / 2)
  have hS_pd : IsPD S := isPD_matPosRpow hX (1 / 2)
  have hSH : Sᴴ = S := isHermitian_matPosRpow X (1 / 2)
  have hS2 : S * S = X := matPosRpow_half_sq_of_isPSD hX.isPSD
  have htr_eq : Matrix.trace (X * Y) = Matrix.trace (S * Y * Sᴴ) := by
    rw [← hS2, hSH, Matrix.mul_assoc S S Y, Matrix.trace_mul_comm S (S * Y), Matrix.mul_assoc]
  rw [htr_eq]
  let Z : Matrix (Fin L) (Fin L) ℂ := S * Y * Sᴴ
  have hZ_pd : IsPD Z := by
    refine ⟨(hY.isPSD.conj S).1, fun v hv => ?_⟩
    rw [vecQuad_conj S Y v]
    refine hY.2 (Sᴴ *ᵥ v) fun hSv0 => hv ?_
    have hSinv : matPosRpow X (-(1 / 2)) * S = 1 := matPosRpow_neg_mul_self hX (1 / 2)
    calc
      v = (matPosRpow X (-(1 / 2)) * S) *ᵥ v := by rw [hSinv, one_mulVec]
      _ = matPosRpow X (-(1 / 2)) *ᵥ (Sᴴ *ᵥ v) := by rw [hSH, mulVec_mulVec]
      _ = 0 := by rw [hSv0, mulVec_zero]
  constructor
  · have htrZ : (Matrix.trace Z).re = ∑ i : Fin L, hZ_pd.1.eigenvalues i := by
      conv_lhs => rw [← matCFC_id hZ_pd.1]
      rw [matCFC_trace, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
    rw [htrZ]
    let i₀ : Fin L := ⟨0, hL⟩
    exact Finset.sum_pos' (fun i _ => le_of_lt (hZ_pd.eigenvalues_pos i))
      ⟨i₀, Finset.mem_univ i₀, hZ_pd.eigenvalues_pos i₀⟩
  · have htrZ_c : Matrix.trace Z = ∑ i : Fin L, ((hZ_pd.1.eigenvalues i : ℝ) : ℂ) := by
      conv_lhs => rw [← matCFC_id hZ_pd.1]
      exact matCFC_trace hZ_pd.1 _
    rw [htrZ_c, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => Complex.ofReal_im _

lemma isOrthProj_hsNormSq_le_dim {L : ℕ} {E : Matrix (Fin L) (Fin L) ℂ}
    (hE : IsOrthProj E) :
    hsNormSq E ≤ (L : ℝ) := by
  unfold hsNormSq
  rw [hE.1.eq, hE.2]
  have hle : E ≼ₗ (1 : Matrix (Fin L) (Fin L) ℂ) := hE.sub_one.isPSD
  have htr := trace_mul_re_le_of_loewner (isPSD_one L) hle
  rw [Matrix.one_mul, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re] at htr
  exact htr

/-- **Single-Space Grid Petz Estimate (Unit-Trace Normalized Form)**:
    For any `L > 0`, `J ≥ 1`, and unit-trace strictly positive definite `A, B ∈ M_L(ℂ)`,
    `(Re Tr M(A, B))^{1 / h} ≤ (2 J)^{2 / h} * L^{(1 - h) / h} * (Re Tr(A^s B^{1 - s}))^{1 - 1 / J}`. -/
lemma single_space_grid_petz_bound_unit_trace {s h : ℝ}
    (M : CircleTreeMatrixFunctional s h)
    {L : ℕ} (hL : 0 < L) {A B : Matrix (Fin L) (Fin L) ℂ}
    (hA : IsPD A) (hB : IsPD B)
    (hA_tr : (Matrix.trace A).re = 1) (hB_tr : (Matrix.trace B).re = 1)
    {J : ℕ} (hJ : 1 ≤ J) :
    ((Matrix.trace (M.eval A B)).re) ^ (1 / h) ≤
      ((2 : ℝ) * (J : ℝ)) ^ (2 / h) * ((L : ℝ) ^ ((1 - h) / h)) *
        ((Matrix.trace (matPosRpow A s * matPosRpow B (1 - s))).re) ^ (1 - 1 / (J : ℝ)) := by
  let q : ℝ := 1 - s
  have hs_pos := M.hs_pos
  have hs_lt := M.hs_lt_one
  have hh_pos := M.hh_pos
  have hh_le := M.hh_le_one
  have hq_pos : 0 < q := sub_pos.mpr hs_lt
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hJ)
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let Y : Matrix (Fin L) (Fin L) ℂ := M.eval A B
  have hY_psd : IsPSD Y := M.eval_psd hA hB
  let Z : ℝ := (Matrix.trace (matPosRpow A s * matPosRpow B q)).re
  have hZ_pos : 0 < Z :=
    (trace_mul_isPD_pos_and_im_zero hL (isPD_matPosRpow hA s) (isPD_matPosRpow hB q)).1
  have hhsNormSq_Y : hsNormSq ((1 : Matrix (Fin L) (Fin L) ℂ) * matPosRpow Y (1 / 2)) =
      (Matrix.trace Y).re := by
    rw [hsNormSq_mul_sqrt_eq_trace 1 hY_psd, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
  by_cases hZ_ge1 : 1 ≤ Z
  · -- Easy case `Z ≥ 1`: apply Theorem C directly with `T = 1`!
    have hC1 := hs_norm_sq_holder_of_unit_vec_bound hs_pos hs_lt hh_pos hh_le
      hA.isPSD hB.isPSD hY_psd (M.unit_vec_bound hA hB) (1 : Matrix (Fin L) (Fin L) ℂ)
    have htrA1 : hsNormSq ((1 : Matrix (Fin L) (Fin L) ℂ) * matPosRpow A (1 / 2)) = 1 := by
      rw [hsNormSq_mul_sqrt_eq_trace 1 hA.isPSD, Matrix.one_mul, conjTranspose_one,
          Matrix.mul_one, hA_tr]
    have htrB1 : hsNormSq ((1 : Matrix (Fin L) (Fin L) ℂ) * matPosRpow B (1 / 2)) = 1 := by
      rw [hsNormSq_mul_sqrt_eq_trace 1 hB.isPSD, Matrix.one_mul, conjTranspose_one,
          Matrix.mul_one, hB_tr]
    have htr1 : hsNormSq (1 : Matrix (Fin L) (Fin L) ℂ) = (L : ℝ) := by
      unfold hsNormSq
      rw [conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
    rw [hhsNormSq_Y, htrA1, htrB1, htr1, Real.one_rpow, Real.one_rpow, one_mul, one_mul] at hC1
    have hpow := Real.rpow_le_rpow hY_psd.trace_re_nonneg hC1 (le_of_lt (div_pos zero_lt_one hh_pos))
    rw [← Real.rpow_mul hL_nn, mul_one_div] at hpow
    have hfac1 : 1 ≤ ((2 : ℝ) * (J : ℝ)) ^ (2 / h) :=
      Real.one_le_rpow (by linarith) (le_of_lt (div_pos zero_lt_two hh_pos))
    have h1J_nn : 0 ≤ 1 - 1 / (J : ℝ) := by
      have hdiv_le : 1 / (J : ℝ) ≤ 1 := div_le_one_of_le₀ hJ_ge1 (le_of_lt hJ_pos)
      linarith
    have hfacZ : 1 ≤ Z ^ (1 - 1 / (J : ℝ)) := Real.one_le_rpow hZ_ge1 h1J_nn
    have hL_pow_nn : 0 ≤ (L : ℝ) ^ ((1 - h) / h) := Real.rpow_nonneg hL_nn _
    calc
      ((Matrix.trace Y).re) ^ (1 / h)
          ≤ (L : ℝ) ^ ((1 - h) / h) := hpow
      _ = 1 * ((L : ℝ) ^ ((1 - h) / h)) * 1 := by ring
      _ ≤ ((2 : ℝ) * (J : ℝ)) ^ (2 / h) * ((L : ℝ) ^ ((1 - h) / h)) *
            Z ^ (1 - 1 / (J : ℝ)) := by
            have hm1 : 1 * ((L : ℝ) ^ ((1 - h) / h)) ≤
                ((2 : ℝ) * (J : ℝ)) ^ (2 / h) * ((L : ℝ) ^ ((1 - h) / h)) :=
              mul_le_mul_of_nonneg_right hfac1 hL_pow_nn
            have hm2 := mul_le_mul hm1 hfacZ zero_le_one
              (mul_nonneg (by positivity) hL_pow_nn)
            simpa only [mul_one] using hm2
  · -- Core case `0 < Z < 1`: `g = -log Z > 0`, `J`-segment telescoping projection grid!
    have hZ_lt1 : Z < 1 := lt_of_not_ge hZ_ge1
    let g : ℝ := -Real.log Z
    have hg_pos : 0 < g := neg_pos.mpr (Real.log_neg hZ_pos hZ_lt1)
    have hexp_neg_g : Real.exp (-g) = Z := by
      dsimp only [g]; rw [neg_neg, Real.exp_log hZ_pos]
    let x : ℕ → ℝ := fun k => ((k : ℝ) / (J : ℝ)) * (g / s)
    let y : ℕ → ℝ := fun k => (((J : ℝ) - (k : ℝ)) / (J : ℝ)) * (g / q)
    have hlin_grid : ∀ k : ℕ, s * x k + q * y k = g := by
      intro k
      dsimp only [x, y]
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      have hJ_ne : (J : ℝ) ≠ 0 := ne_of_gt hJ_pos
      field_simp [hs_ne, hq_ne, hJ_ne]
      ring
    -- Define boundary-pinned orthogonal projections `E_grid k` for `k = 0, ..., J`:
    -- `E_grid 0 = 1`, `E_grid k = nonposSpecProj (exp(x_k) • A - exp(y_k) • B)` for `0 < k < J`,
    -- and `E_grid k = 0` for `k ≥ J`!
    let U_k : ℕ → Matrix (Fin L) (Fin L) ℂ := fun k => ((Real.exp (x k) : ℝ) : ℂ) • A
    let V_k : ℕ → Matrix (Fin L) (Fin L) ℂ := fun k => ((Real.exp (y k) : ℝ) : ℂ) • B
    have hUk_pd : ∀ k : ℕ, IsPD (U_k k) := fun k => by
      refine ⟨(hA.isPSD.smul_real (le_of_lt (Real.exp_pos _))).1, fun v hv => ?_⟩
      dsimp only [U_k]
      rw [vecQuad_smul_real]
      exact mul_pos (Real.exp_pos _) (hA.2 v hv)
    have hVk_pd : ∀ k : ℕ, IsPD (V_k k) := fun k => by
      refine ⟨(hB.isPSD.smul_real (le_of_lt (Real.exp_pos _))).1, fun v hv => ?_⟩
      dsimp only [V_k]
      rw [vecQuad_smul_real]
      exact mul_pos (Real.exp_pos _) (hB.2 v hv)
    let E_grid : ℕ → Matrix (Fin L) (Fin L) ℂ := fun k =>
      if k = 0 then 1
      else if k < J then nonposSpecProj ((hUk_pd k).1.sub (hVk_pd k).1)
      else 0
    have hE_orth : ∀ k : ℕ, IsOrthProj (E_grid k) := by
      intro k
      dsimp only [E_grid]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        exact ⟨isHermitian_one, Matrix.mul_one 1⟩
      · simp only [hk0, ↓reduceIte]
        by_cases hkJ : k < J
        · simp only [hkJ, ↓reduceIte]
          exact isOrthProj_nonposSpecProj _
        · simp only [hkJ, ↓reduceIte]
          exact ⟨isHermitian_zero, Matrix.mul_zero 0⟩
    have hE_bounds : ∀ k : ℕ, k ≤ J →
        (Matrix.trace (E_grid k * A)).re ≤ Real.exp (-x k) ∧
        (Matrix.trace ((1 - E_grid k) * B)).re ≤ Real.exp (-y k) := by
      intro k hk_le
      by_cases hk0 : k = 0
      · subst hk0
        have hE0 : E_grid 0 = 1 := by dsimp only [E_grid]; simp
        have hx0 : -x 0 = 0 := by dsimp only [x]; simp
        rw [hE0, hx0, Real.exp_zero, Matrix.one_mul, hA_tr, sub_self, Matrix.zero_mul,
            trace_zero, Complex.zero_re]
        exact ⟨le_refl 1, le_of_lt (Real.exp_pos _)⟩
      · by_cases hkJ : k < J
        · have hEk : E_grid k = nonposSpecProj ((hUk_pd k).1.sub (hVk_pd k).1) := by
            dsimp only [E_grid]; simp [hk0, hkJ]
          have hnp := quantum_neyman_pearson_audenaert_pd (hUk_pd k) (hVk_pd k) hs_pos hs_lt
          change (Matrix.trace (nonposSpecProj ((hUk_pd k).1.sub (hVk_pd k).1) * U_k k)).re +
              (Matrix.trace ((1 - nonposSpecProj ((hUk_pd k).1.sub (hVk_pd k).1)) * V_k k)).re ≤
              (Matrix.trace (matPosRpow (U_k k) s * matPosRpow (V_k k) q)).re at hnp
          rw [← hEk] at hnp
          have htr1 : (Matrix.trace (E_grid k * U_k k)).re =
              Real.exp (x k) * (Matrix.trace (E_grid k * A)).re := by
            dsimp only [U_k]
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have htr2 : (Matrix.trace ((1 - E_grid k) * V_k k)).re =
              Real.exp (y k) * (Matrix.trace ((1 - E_grid k) * B)).re := by
            dsimp only [V_k]
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          have hrhs1 : (Matrix.trace (matPosRpow (U_k k) s * matPosRpow (V_k k) q)).re = 1 := by
            dsimp only [U_k, V_k]
            rw [matPosRpow_smul_pos hA.1 (Real.exp_pos (x k)) s,
                matPosRpow_smul_pos hB.1 (Real.exp_pos (y k)) q,
                Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
                ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero,
                ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
            have hlin_k : x k * s + y k * q = g := by
              rw [mul_comm (x k) s, mul_comm (y k) q]; exact hlin_grid k
            change Real.exp (x k * s + y k * q) * Z = 1
            rw [hlin_k, ← hexp_neg_g, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [htr1, htr2, hrhs1] at hnp
          have htermA_nn : 0 ≤ (Matrix.trace (E_grid k * A)).re := by
            have h0A : (0 : Matrix (Fin L) (Fin L) ℂ) ≼ₗ A := by
              rw [LoewnerLE, sub_zero]; exact hA.isPSD
            have h := trace_mul_re_le_of_loewner (hE_orth k).isPSD h0A
            rwa [Matrix.mul_zero, trace_zero, Complex.zero_re] at h
          have htermB_nn : 0 ≤ (Matrix.trace ((1 - E_grid k) * B)).re := by
            have h0B : (0 : Matrix (Fin L) (Fin L) ℂ) ≼ₗ B := by
              rw [LoewnerLE, sub_zero]; exact hB.isPSD
            have h := trace_mul_re_le_of_loewner (hE_orth k).sub_one.isPSD h0B
            rwa [Matrix.mul_zero, trace_zero, Complex.zero_re] at h
          have hA_le1 : Real.exp (x k) * (Matrix.trace (E_grid k * A)).re ≤ 1 := by
            have h2nn : 0 ≤ Real.exp (y k) * (Matrix.trace ((1 - E_grid k) * B)).re :=
              mul_nonneg (le_of_lt (Real.exp_pos _)) htermB_nn
            linarith
          have hB_le1 : Real.exp (y k) * (Matrix.trace ((1 - E_grid k) * B)).re ≤ 1 := by
            have h1nn : 0 ≤ Real.exp (x k) * (Matrix.trace (E_grid k * A)).re :=
              mul_nonneg (le_of_lt (Real.exp_pos _)) htermA_nn
            linarith
          refine ⟨?_, ?_⟩
          · have hm := mul_le_mul_of_nonneg_left hA_le1 (le_of_lt (Real.exp_pos (-x k)))
            rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hm
          · have hm := mul_le_mul_of_nonneg_left hB_le1 (le_of_lt (Real.exp_pos (-y k)))
            rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hm
        · have hk_eq : k = J := by omega
          have hJ_ne0 : J ≠ 0 := by omega
          rw [hk_eq]
          have hEJ : E_grid J = 0 := by
            dsimp only [E_grid]; simp [hJ_ne0]
          have hyJ : -y J = 0 := by dsimp only [y]; simp
          rw [hEJ, hyJ, Real.exp_zero, Matrix.zero_mul, trace_zero, Complex.zero_re,
              sub_zero, Matrix.one_mul, hB_tr]
          exact ⟨le_of_lt (Real.exp_pos _), le_refl 1⟩
    -- Non-nested telescoping projection differences `T_diff j = E_grid j - E_grid (j + 1)`!
    let T_diff : Fin J → Matrix (Fin L) (Fin L) ℂ := fun j => E_grid j.1 - E_grid (j.1 + 1)
    have hT_sum : ∑ j : Fin J, T_diff j = 1 := by
      have htel : ∀ m : ℕ, (∑ k ∈ Finset.range m, (E_grid k - E_grid (k + 1))) =
          E_grid 0 - E_grid m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          abel
      have hfin_eq : (∑ j : Fin J, T_diff j) =
          ∑ k ∈ Finset.range J, (E_grid k - E_grid (k + 1)) :=
        Fin.sum_univ_eq_sum_range (fun k => E_grid k - E_grid (k + 1)) J
      have hE0 : E_grid 0 = 1 := by dsimp only [E_grid]; simp
      have hEJ : E_grid J = 0 := by
        have hJ_ne0 : J ≠ 0 := by omega
        dsimp only [E_grid]; simp [hJ_ne0]
      rw [hfin_eq, htel J, hE0, hEJ, sub_zero]
    -- Uniform HS norm bound on each branch `T_diff j * Y^{1/2}`!
    let branchBound : ℝ :=
      2 * ((L : ℝ) ^ ((1 - h) / 2)) * Real.exp (-(h * (g - g / (J : ℝ)) / 2))
    have hbranch_le : ∀ j : Fin J,
        hsNorm (T_diff j * matPosRpow Y (1 / 2)) ≤ branchBound := by
      intro j
      have hj_le : j.1 ≤ J := le_of_lt j.2
      have hj1_le : j.1 + 1 ≤ J := j.2
      have horth_mul_sqrt : ∀ {E : Matrix (Fin L) (Fin L) ℂ} (hE : IsOrthProj E)
          {X : Matrix (Fin L) (Fin L) ℂ} (hX : IsPSD X),
          hsNormSq (E * matPosRpow X (1 / 2)) = (Matrix.trace (E * X)).re := by
        intro E hE X hX
        rw [hsNormSq_mul_sqrt_eq_trace E hX, hE.1.eq, Matrix.trace_mul_cycle E X E, hE.2]
      -- 1) Bound `hsNorm (T_diff j * A^{1/2}) ≤ 2 * exp(-x j / 2)`
      have hTA : hsNorm (T_diff j * matPosRpow A (1 / 2)) ≤ 2 * Real.exp (-x j.1 / 2) := by
        have hsub : T_diff j * matPosRpow A (1 / 2) =
            E_grid j.1 * matPosRpow A (1 / 2) - E_grid (j.1 + 1) * matPosRpow A (1 / 2) :=
          Matrix.sub_mul _ _ _
        rw [hsub]
        have h1 : hsNorm (E_grid j.1 * matPosRpow A (1 / 2)) ≤ Real.exp (-x j.1 / 2) := by
          unfold hsNorm
          rw [horth_mul_sqrt (hE_orth j.1) hA.isPSD]
          have hb := Real.sqrt_le_sqrt (hE_bounds j.1 hj_le).1
          have hexp_sq : Real.exp (-x j.1) = (Real.exp (-x j.1 / 2)) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rwa [hexp_sq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at hb
        have h2 : hsNorm (E_grid (j.1 + 1) * matPosRpow A (1 / 2)) ≤ Real.exp (-x j.1 / 2) := by
          unfold hsNorm
          rw [horth_mul_sqrt (hE_orth (j.1 + 1)) hA.isPSD]
          have hx_mono : x j.1 ≤ x (j.1 + 1) := by
            dsimp only [x]
            have hle_k : (j.1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ j.1)
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hle_k (le_of_lt hJ_pos))
              (le_of_lt (div_pos hg_pos hs_pos))
          have htr_le : (Matrix.trace (E_grid (j.1 + 1) * A)).re ≤ Real.exp (-x j.1) :=
            le_trans (hE_bounds (j.1 + 1) hj1_le).1 (Real.exp_le_exp.mpr (by linarith))
          have hb := Real.sqrt_le_sqrt htr_le
          have hexp_sq : Real.exp (-x j.1) = (Real.exp (-x j.1 / 2)) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rwa [hexp_sq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at hb
        calc
          hsNorm (E_grid j.1 * matPosRpow A (1 / 2) - E_grid (j.1 + 1) * matPosRpow A (1 / 2))
              ≤ hsNorm (E_grid j.1 * matPosRpow A (1 / 2)) +
                  hsNorm (E_grid (j.1 + 1) * matPosRpow A (1 / 2)) := hsNorm_sub_le _ _
          _ ≤ 2 * Real.exp (-x j.1 / 2) := by linarith
      -- 2) Bound `hsNorm (T_diff j * B^{1/2}) ≤ 2 * exp(-y (j + 1) / 2)`
      have hTB : hsNorm (T_diff j * matPosRpow B (1 / 2)) ≤ 2 * Real.exp (-y (j.1 + 1) / 2) := by
        have hcomp_eq : T_diff j = (1 - E_grid (j.1 + 1)) - (1 - E_grid j.1) := by
          dsimp only [T_diff]; abel
        have hsub : T_diff j * matPosRpow B (1 / 2) =
            (1 - E_grid (j.1 + 1)) * matPosRpow B (1 / 2) -
              (1 - E_grid j.1) * matPosRpow B (1 / 2) := by
          rw [hcomp_eq, Matrix.sub_mul]
        rw [hsub]
        have h1 : hsNorm ((1 - E_grid (j.1 + 1)) * matPosRpow B (1 / 2)) ≤
            Real.exp (-y (j.1 + 1) / 2) := by
          unfold hsNorm
          rw [horth_mul_sqrt (hE_orth (j.1 + 1)).sub_one hB.isPSD]
          have hb := Real.sqrt_le_sqrt (hE_bounds (j.1 + 1) hj1_le).2
          have hexp_sq : Real.exp (-y (j.1 + 1)) = (Real.exp (-y (j.1 + 1) / 2)) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rwa [hexp_sq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at hb
        have h2 : hsNorm ((1 - E_grid j.1) * matPosRpow B (1 / 2)) ≤
            Real.exp (-y (j.1 + 1) / 2) := by
          unfold hsNorm
          rw [horth_mul_sqrt (hE_orth j.1).sub_one hB.isPSD]
          have hy_anti : y (j.1 + 1) ≤ y j.1 := by
            dsimp only [y]
            have hle_k : (J : ℝ) - ((j.1 + 1 : ℕ) : ℝ) ≤ (J : ℝ) - (j.1 : ℝ) := by
              push_cast; linarith
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hle_k (le_of_lt hJ_pos))
              (le_of_lt (div_pos hg_pos hq_pos))
          have htr_le : (Matrix.trace ((1 - E_grid j.1) * B)).re ≤ Real.exp (-y (j.1 + 1)) :=
            le_trans (hE_bounds j.1 hj_le).2 (Real.exp_le_exp.mpr (by linarith))
          have hb := Real.sqrt_le_sqrt htr_le
          have hexp_sq : Real.exp (-y (j.1 + 1)) = (Real.exp (-y (j.1 + 1) / 2)) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rwa [hexp_sq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at hb
        calc
          hsNorm ((1 - E_grid (j.1 + 1)) * matPosRpow B (1 / 2) -
              (1 - E_grid j.1) * matPosRpow B (1 / 2))
              ≤ hsNorm ((1 - E_grid (j.1 + 1)) * matPosRpow B (1 / 2)) +
                  hsNorm ((1 - E_grid j.1) * matPosRpow B (1 / 2)) := hsNorm_sub_le _ _
          _ ≤ 2 * Real.exp (-y (j.1 + 1) / 2) := by linarith
      -- 3) Bound `hsNorm (T_diff j) ≤ 2 * √L`
      have hTT : hsNorm (T_diff j) ≤ 2 * Real.sqrt (L : ℝ) := by
        have h1 : hsNorm (E_grid j.1) ≤ Real.sqrt (L : ℝ) :=
          Real.sqrt_le_sqrt (isOrthProj_hsNormSq_le_dim (hE_orth j.1))
        have h2 : hsNorm (E_grid (j.1 + 1)) ≤ Real.sqrt (L : ℝ) :=
          Real.sqrt_le_sqrt (isOrthProj_hsNormSq_le_dim (hE_orth (j.1 + 1)))
        calc
          hsNorm (T_diff j) ≤ hsNorm (E_grid j.1) + hsNorm (E_grid (j.1 + 1)) :=
            hsNorm_sub_le _ _
          _ ≤ 2 * Real.sqrt (L : ℝ) := by linarith
      -- 4) Combine via Theorem C (`hs_norm_holder_of_unit_vec_bound`)!
      have hC_j := hs_norm_holder_of_unit_vec_bound hs_pos hs_lt hh_pos hh_le
        hA.isPSD hB.isPSD hY_psd (M.unit_vec_bound hA hB) (T_diff j)
      have hpowA := Real.rpow_le_rpow (hsNorm_nonneg _) hTA (le_of_lt (mul_pos hh_pos hs_pos))
      have hpowB := Real.rpow_le_rpow (hsNorm_nonneg _) hTB (le_of_lt (mul_pos hh_pos hq_pos))
      have hpowT := Real.rpow_le_rpow (hsNorm_nonneg _) hTT (sub_nonneg.mpr hh_le)
      have hprod_le :
          (hsNorm (T_diff j * matPosRpow A (1 / 2))) ^ (h * s) *
            (hsNorm (T_diff j * matPosRpow B (1 / 2))) ^ (h * q) *
            (hsNorm (T_diff j)) ^ (1 - h) ≤
          (2 * Real.exp (-x j.1 / 2)) ^ (h * s) *
            (2 * Real.exp (-y (j.1 + 1) / 2)) ^ (h * q) *
            (2 * Real.sqrt (L : ℝ)) ^ (1 - h) := by
        have hm12 := mul_le_mul hpowA hpowB
          (Real.rpow_nonneg (hsNorm_nonneg _) _)
          (Real.rpow_nonneg (by positivity) _)
        exact mul_le_mul hm12 hpowT
          (Real.rpow_nonneg (hsNorm_nonneg _) _)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
      have hrhs_simp :
          (2 * Real.exp (-x j.1 / 2)) ^ (h * s) *
            (2 * Real.exp (-y (j.1 + 1) / 2)) ^ (h * q) *
            (2 * Real.sqrt (L : ℝ)) ^ (1 - h) = branchBound := by
        rw [Real.mul_rpow zero_le_two (le_of_lt (Real.exp_pos _)),
            Real.mul_rpow zero_le_two (le_of_lt (Real.exp_pos _)),
            Real.mul_rpow zero_le_two (Real.sqrt_nonneg _),
            ← Real.exp_mul, ← Real.exp_mul,
            Real.sqrt_eq_rpow, ← Real.rpow_mul hL_nn]
        have h2_combine : (2 : ℝ) ^ (h * s) * (2 : ℝ) ^ (h * q) * (2 : ℝ) ^ (1 - h) = 2 := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          have hw : h * s + h * q + (1 - h) = 1 := by dsimp only [q]; ring
          rw [hw, Real.rpow_one]
        have hexp_combine :
            Real.exp (-x j.1 / 2 * (h * s)) * Real.exp (-y (j.1 + 1) / 2 * (h * q)) =
              Real.exp (-(h * (g - g / (J : ℝ)) / 2)) := by
          rw [← Real.exp_add]
          congr 1
          have hstep_xy : s * x j.1 + q * y (j.1 + 1) = g - g / (J : ℝ) := by
            have hy_diff : q * y j.1 - q * y (j.1 + 1) = g / (J : ℝ) := by
              dsimp only [y]
              push_cast
              have hq_ne : q ≠ 0 := ne_of_gt hq_pos
              have hJ_ne : (J : ℝ) ≠ 0 := ne_of_gt hJ_pos
              field_simp [hq_ne, hJ_ne]
              ring
            have hlin_j := hlin_grid j.1
            linarith
          calc
            -x j.1 / 2 * (h * s) + -y (j.1 + 1) / 2 * (h * q)
                = -(h * (s * x j.1 + q * y (j.1 + 1)) / 2) := by ring
            _ = -(h * (g - g / (J : ℝ)) / 2) := by rw [hstep_xy]
        have hL_exp : (1 / 2 : ℝ) * (1 - h) = (1 - h) / 2 := by ring
        rw [hL_exp]
        dsimp only [branchBound]
        calc
          ((2 : ℝ) ^ (h * s) * Real.exp (-x j.1 / 2 * (h * s))) *
              ((2 : ℝ) ^ (h * q) * Real.exp (-y (j.1 + 1) / 2 * (h * q))) *
              ((2 : ℝ) ^ (1 - h) * (L : ℝ) ^ ((1 - h) / 2))
              = ((2 : ℝ) ^ (h * s) * (2 : ℝ) ^ (h * q) * (2 : ℝ) ^ (1 - h)) *
                  ((L : ℝ) ^ ((1 - h) / 2)) *
                  (Real.exp (-x j.1 / 2 * (h * s)) * Real.exp (-y (j.1 + 1) / 2 * (h * q))) := by
                ring
          _ = 2 * ((L : ℝ) ^ ((1 - h) / 2)) * Real.exp (-(h * (g - g / (J : ℝ)) / 2)) := by
                rw [h2_combine, hexp_combine]
      exact le_trans hC_j (hrhs_simp ▸ hprod_le)
    -- Sum over `j : Fin J` via HS triangle inequality!
    have hsqrt_trY : Real.sqrt ((Matrix.trace Y).re) ≤ (J : ℝ) * branchBound := by
      have hlhs_eq : Real.sqrt ((Matrix.trace Y).re) =
          hsNorm (∑ j : Fin J, T_diff j * matPosRpow Y (1 / 2)) := by
        rw [← Matrix.sum_mul, hT_sum]
        unfold hsNorm
        rw [hhsNormSq_Y]
      rw [hlhs_eq]
      calc
        hsNorm (∑ j : Fin J, T_diff j * matPosRpow Y (1 / 2))
            ≤ ∑ j : Fin J, hsNorm (T_diff j * matPosRpow Y (1 / 2)) := hsNorm_sum_le _ _
        _ ≤ ∑ _j : Fin J, branchBound := Finset.sum_le_sum fun j _ => hbranch_le j
        _ = (J : ℝ) * branchBound := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Raise both sides to the positive power `2 / h > 0`!
    have hpow2h := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_trY
      (le_of_lt (div_pos zero_lt_two hh_pos))
    have hlhs_pow : (Real.sqrt ((Matrix.trace Y).re)) ^ (2 / h) =
        ((Matrix.trace Y).re) ^ (1 / h) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY_psd.trace_re_nonneg]
      congr 1; ring
    have hrhs_pow : ((J : ℝ) * branchBound) ^ (2 / h) =
        ((2 : ℝ) * (J : ℝ)) ^ (2 / h) * ((L : ℝ) ^ ((1 - h) / h)) *
          Z ^ (1 - 1 / (J : ℝ)) := by
      have hreord : (J : ℝ) * branchBound =
          ((2 : ℝ) * (J : ℝ)) * ((L : ℝ) ^ ((1 - h) / 2)) *
            Real.exp (-(h * (g - g / (J : ℝ)) / 2)) := by
        dsimp only [branchBound]; ring
      rw [hreord,
          Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hL_nn _))
            (le_of_lt (Real.exp_pos _)),
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hL_nn _),
          ← Real.rpow_mul hL_nn, ← Real.exp_mul]
      have hL_e : ((1 - h) / 2) * (2 / h) = (1 - h) / h := by
        field_simp [ne_of_gt hh_pos]
      have hexp_e : -(h * (g - g / (J : ℝ)) / 2) * (2 / h) =
          (-g) * (1 - 1 / (J : ℝ)) := by
        have hh_ne : h ≠ 0 := ne_of_gt hh_pos
        field_simp [hh_ne]
      rw [hL_e, hexp_e, Real.exp_mul, hexp_neg_g]
    rwa [hlhs_pow, hrhs_pow] at hpow2h

/-- **Single-Space Grid Petz Estimate (General Positive Definite `A, B`)**:
    Removes the unit-trace restriction by positive scalar homogeneity of `M`. -/
lemma single_space_grid_petz_bound {s h : ℝ}
    (M : CircleTreeMatrixFunctional s h)
    {L : ℕ} (hL : 0 < L) {A B : Matrix (Fin L) (Fin L) ℂ}
    (hA : IsPD A) (hB : IsPD B) {J : ℕ} (hJ : 1 ≤ J) :
    petzFunctional M A B ≤
      ((2 : ℝ) * (J : ℝ)) ^ (2 / h) * ((L : ℝ) ^ ((1 - h) / h)) *
        (((Matrix.trace A).re ^ s * (Matrix.trace B).re ^ (1 - s)) ^ (1 / (J : ℝ))) *
        ((Matrix.trace (matPosRpow A s * matPosRpow B (1 - s))).re) ^ (1 - 1 / (J : ℝ)) := by
  have hs_pos := M.hs_pos
  have hs_lt := M.hs_lt_one
  have hh_pos := M.hh_pos
  have hh_le := M.hh_le_one
  let q : ℝ := 1 - s
  have hq_pos : 0 < q := sub_pos.mpr hs_lt
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hJ)
  have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have h1J_nn : 0 ≤ 1 - 1 / (J : ℝ) := by
    have hdiv_le : 1 / (J : ℝ) ≤ 1 := div_le_one_of_le₀ hJ_ge1 (le_of_lt hJ_pos)
    linarith
  have ha_pos : 0 < (Matrix.trace A).re := by
    have h := (trace_mul_isPD_pos_and_im_zero hL hA (isPD_one L)).1
    rwa [Matrix.mul_one] at h
  have hb_pos : 0 < (Matrix.trace B).re := by
    have h := (trace_mul_isPD_pos_and_im_zero hL hB (isPD_one L)).1
    rwa [Matrix.mul_one] at h
  let a : ℝ := (Matrix.trace A).re
  let b : ℝ := (Matrix.trace B).re
  let A₁ : Matrix (Fin L) (Fin L) ℂ := ((a⁻¹ : ℝ) : ℂ) • A
  let B₁ : Matrix (Fin L) (Fin L) ℂ := ((b⁻¹ : ℝ) : ℂ) • B
  have hA₁_pd : IsPD A₁ := by
    refine ⟨(hA.isPSD.smul_real (inv_nonneg.mpr (le_of_lt ha_pos))).1, fun v hv => ?_⟩
    dsimp only [A₁]; rw [vecQuad_smul_real]
    exact mul_pos (inv_pos.mpr ha_pos) (hA.2 v hv)
  have hB₁_pd : IsPD B₁ := by
    refine ⟨(hB.isPSD.smul_real (inv_nonneg.mpr (le_of_lt hb_pos))).1, fun v hv => ?_⟩
    dsimp only [B₁]; rw [vecQuad_smul_real]
    exact mul_pos (inv_pos.mpr hb_pos) (hB.2 v hv)
  have hA₁_tr : (Matrix.trace A₁).re = 1 := by
    dsimp only [A₁]
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    exact inv_mul_cancel₀ (ne_of_gt ha_pos)
  have hB₁_tr : (Matrix.trace B₁).re = 1 := by
    dsimp only [B₁]
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    exact inv_mul_cancel₀ (ne_of_gt hb_pos)
  have hA_rec : A = (a : ℂ) • A₁ := by
    dsimp only [A₁]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt ha_pos),
        Complex.ofReal_one, one_smul]
  have hB_rec : B = (b : ℂ) • B₁ := by
    dsimp only [B₁]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hb_pos),
        Complex.ofReal_one, one_smul]
  have hunit_est := single_space_grid_petz_bound_unit_trace M hL hA₁_pd hB₁_pd hA₁_tr hB₁_tr hJ
  have hM_scale : ((Matrix.trace (M.eval A B)).re) ^ (1 / h) =
      (a ^ s * b ^ q) * ((Matrix.trace (M.eval A₁ B₁)).re) ^ (1 / h) := by
    conv_lhs => rw [hA_rec, hB_rec, M.homog_pos hA₁_pd hB₁_pd ha_pos hb_pos]
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hsc_pos : 0 ≤ a ^ (h * s) * b ^ (h * q) :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt ha_pos) _) (Real.rpow_nonneg (le_of_lt hb_pos) _)
    rw [Real.mul_rpow hsc_pos (M.eval_psd hA₁_pd hB₁_pd).trace_re_nonneg,
        Real.mul_rpow (Real.rpow_nonneg (le_of_lt ha_pos) _)
          (Real.rpow_nonneg (le_of_lt hb_pos) _),
        ← Real.rpow_mul (le_of_lt ha_pos), ← Real.rpow_mul (le_of_lt hb_pos)]
    have he1 : (h * s) * (1 / h) = s := by field_simp [ne_of_gt hh_pos]
    have he2 : (h * q) * (1 / h) = q := by field_simp [ne_of_gt hh_pos]
    rw [he1, he2]
  have hZ_scale : (Matrix.trace (matPosRpow A s * matPosRpow B q)).re =
      (a ^ s * b ^ q) * (Matrix.trace (matPosRpow A₁ s * matPosRpow B₁ q)).re := by
    conv_lhs =>
      rw [hA_rec, hB_rec,
          matPosRpow_smul_pos hA₁_pd.1 ha_pos s,
          matPosRpow_smul_pos hB₁_pd.1 hb_pos q]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
  have hpetz_le_trpow : petzFunctional M A B ≤ ((Matrix.trace (M.eval A B)).re) ^ (1 / h) :=
    trace_matPosRpow_inv_le_rpow_trace (M.eval_psd hA hB) hh_pos hh_le
  have hsc_pos : 0 < a ^ s * b ^ q :=
    mul_pos (Real.rpow_pos_of_pos ha_pos s) (Real.rpow_pos_of_pos hb_pos q)
  have hZ₁_pos : 0 < (Matrix.trace (matPosRpow A₁ s * matPosRpow B₁ q)).re :=
    (trace_mul_isPD_pos_and_im_zero hL (isPD_matPosRpow hA₁_pd s) (isPD_matPosRpow hB₁_pd q)).1
  calc
    petzFunctional M A B
        ≤ ((Matrix.trace (M.eval A B)).re) ^ (1 / h) := hpetz_le_trpow
    _ = (a ^ s * b ^ q) * ((Matrix.trace (M.eval A₁ B₁)).re) ^ (1 / h) := hM_scale
    _ ≤ (a ^ s * b ^ q) *
          (((2 : ℝ) * (J : ℝ)) ^ (2 / h) * ((L : ℝ) ^ ((1 - h) / h)) *
            ((Matrix.trace (matPosRpow A₁ s * matPosRpow B₁ q)).re) ^ (1 - 1 / (J : ℝ))) :=
        mul_le_mul_of_nonneg_left hunit_est (le_of_lt hsc_pos)
    _ = ((2 : ℝ) * (J : ℝ)) ^ (2 / h) * ((L : ℝ) ^ ((1 - h) / h)) *
          ((a ^ s * b ^ q) ^ (1 / (J : ℝ))) *
          ((a ^ s * b ^ q) *
            (Matrix.trace (matPosRpow A₁ s * matPosRpow B₁ q)).re) ^ (1 - 1 / (J : ℝ)) := by
        rw [Real.mul_rpow (le_of_lt hsc_pos) (le_of_lt hZ₁_pos)]
        have hsc_split : a ^ s * b ^ q =
            (a ^ s * b ^ q) ^ (1 / (J : ℝ)) * (a ^ s * b ^ q) ^ (1 - 1 / (J : ℝ)) := by
          rw [← Real.rpow_add hsc_pos]
          have hexp : 1 / (J : ℝ) + (1 - 1 / (J : ℝ)) = 1 := by ring
          rw [hexp, Real.rpow_one]
        conv_lhs => arg 1; rw [hsc_split]
        ring
    _ = ((2 : ℝ) * (J : ℝ)) ^ (2 / h) * ((L : ℝ) ^ ((1 - h) / h)) *
          (((Matrix.trace A).re ^ s * (Matrix.trace B).re ^ (1 - s)) ^ (1 / (J : ℝ))) *
          ((Matrix.trace (matPosRpow A s * matPosRpow B (1 - s))).re) ^ (1 - 1 / (J : ℝ)) := by
        rw [← hZ_scale]

/-! ### Auxiliary `BlockTree` & Tensor-Power Invariance Lemmas for `petzFunctional` -/

lemma isPD_isometry_conj {d₁ d₂ : ℕ}
    {P : Matrix (Fin d₁) (Fin d₁) ℂ} (hP : IsPD P)
    {V : Matrix (Fin d₁) (Fin d₂) ℂ} (hV : Vᴴ * V = 1) :
    IsPD (Vᴴ * P * V) := by
  have hVH : (Vᴴ)ᴴ = V := conjTranspose_conjTranspose V
  refine ⟨?_, fun v hv => ?_⟩
  · have h := (hP.isPSD.conj (Vᴴ)).1
    rwa [hVH] at h
  · have hq := vecQuad_conj (Vᴴ) P v
    rw [hVH] at hq
    rw [hq]
    refine hP.2 (V *ᵥ v) fun hVv0 => hv ?_
    calc
      v = (Vᴴ * V) *ᵥ v := by rw [hV, one_mulVec]
      _ = Vᴴ *ᵥ (V *ᵥ v) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hVv0, mulVec_zero]

lemma CircleTreeMatrixFunctional.iso_covariant {s h : ℝ}
    (M : CircleTreeMatrixFunctional s h) {d₁ d₂ : ℕ} (hdim : d₂ = d₁)
    {P Q : Matrix (Fin d₁) (Fin d₁) ℂ} (hP : IsPD P) (hQ : IsPD Q)
    {W : Matrix (Fin d₁) (Fin d₂) ℂ} (hWW : W * Wᴴ = 1) (hWhW : Wᴴ * W = 1) :
    M.eval (Wᴴ * P * W) (Wᴴ * Q * W) = Wᴴ * M.eval P Q * W := by
  subst hdim
  have h1 : Wᴴ * (Wᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWhW
  have h2 : (Wᴴ)ᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWW
  have hcov := M.unitary_covariant hP hQ h1 h2
  simpa only [conjTranspose_conjTranspose] using hcov

lemma petzFunctional_iso_conj {s h : ℝ}
    (M : CircleTreeMatrixFunctional s h) {d₁ d₂ : ℕ} (hdim : d₂ = d₁)
    {P Q : Matrix (Fin d₁) (Fin d₁) ℂ} (hP : IsPD P) (hQ : IsPD Q)
    {W : Matrix (Fin d₁) (Fin d₂) ℂ} (hWW : W * Wᴴ = 1) (hWhW : Wᴴ * W = 1) :
    petzFunctional M (Wᴴ * P * W) (Wᴴ * Q * W) = petzFunctional M P Q := by
  subst hdim
  unfold petzFunctional
  rw [M.iso_covariant rfl hP hQ hWW hWhW]
  have h1 : Wᴴ * (Wᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWhW
  have h2 : (Wᴴ)ᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWW
  have hpow : matPosRpow (Wᴴ * M.eval P Q * W) (1 / h) =
      Wᴴ * matPosRpow (M.eval P Q) (1 / h) * W := by
    have hc := matPosRpow_unitary_conj (M.eval_psd hP hQ).1 h1 h2 (1 / h)
    simpa only [conjTranspose_conjTranspose] using hc
  rw [hpow, Matrix.trace_mul_cycle (Wᴴ) _ W, hWW, Matrix.one_mul]

lemma trace_matPosRpow_mul_iso_conj {d₁ d₂ : ℕ} (hdim : d₂ = d₁)
    {P Q : Matrix (Fin d₁) (Fin d₁) ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    {W : Matrix (Fin d₁) (Fin d₂) ℂ} (hWW : W * Wᴴ = 1) (hWhW : Wᴴ * W = 1)
    (s q : ℝ) :
    Matrix.trace (matPosRpow (Wᴴ * P * W) s * matPosRpow (Wᴴ * Q * W) q) =
      Matrix.trace (matPosRpow P s * matPosRpow Q q) := by
  subst hdim
  have h1 : Wᴴ * (Wᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWhW
  have h2 : (Wᴴ)ᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWW
  have hp1 := matPosRpow_unitary_conj hP h1 h2 s
  have hp2 := matPosRpow_unitary_conj hQ h1 h2 q
  simp only [conjTranspose_conjTranspose] at hp1 hp2
  rw [hp1, hp2]
  calc
    Matrix.trace ((Wᴴ * matPosRpow P s * W) * (Wᴴ * matPosRpow Q q * W))
        = Matrix.trace (Wᴴ * (matPosRpow P s * (W * Wᴴ) * matPosRpow Q q) * W) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (matPosRpow P s * matPosRpow Q q) := by
          rw [hWW, Matrix.mul_one, Matrix.trace_mul_cycle (Wᴴ) _ W, hWW, Matrix.one_mul]

private lemma isPD_repeatMat_aux {d₀ : ℕ} {A : Matrix (Fin d₀) (Fin d₀) ℂ} (hA : IsPD A) :
    ∀ m : ℕ, IsPD (repeatMat m A)
  | 0 => hA
  | m + 1 => isPD_matDirectSum hA (isPD_repeatMat_aux hA m)

lemma BlockTree.isPD_evalFull : ∀ (T : BlockTree)
    (f : ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
    (∀ ℓ, IsPD (f ℓ)) → IsPD (T.evalFull f)
  | .leaf _ m_mult _, _, hf => isPD_repeatMat_aux (hf ()) m_mult
  | .node L R, _, hf =>
    isPD_matDirectSum
      (L.isPD_evalFull _ fun i => hf (Sum.inl i))
      (R.isPD_evalFull _ fun j => hf (Sum.inr j))

lemma petzFunctional_directSum {s h : ℝ} (M : CircleTreeMatrixFunctional s h)
    {d₁ d₂ : ℕ} {P₁ Q₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {P₂ Q₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hP₁ : IsPD P₁) (hQ₁ : IsPD Q₁) (hP₂ : IsPD P₂) (hQ₂ : IsPD Q₂) :
    petzFunctional M (P₁ ⊕ₘ P₂) (Q₁ ⊕ₘ Q₂) =
      petzFunctional M P₁ Q₁ + petzFunctional M P₂ Q₂ := by
  unfold petzFunctional
  rw [M.directSum_map hP₁ hQ₁ hP₂ hQ₂,
      matPosRpow_matDirectSum (M.eval_psd hP₁ hQ₁).1 (M.eval_psd hP₂ hQ₂).1 (1 / h),
      matDirectSum_trace, Complex.add_re]

lemma petzFunctional_repeatMat {s h : ℝ} (M : CircleTreeMatrixFunctional s h)
    {d₀ : ℕ} {P Q : Matrix (Fin d₀) (Fin d₀) ℂ} (hP : IsPD P) (hQ : IsPD Q) :
    ∀ m : ℕ, petzFunctional M (repeatMat m P) (repeatMat m Q) =
      ((m + 1 : ℕ) : ℝ) * petzFunctional M P Q
  | 0 => by
    change petzFunctional M P Q = ((0 + 1 : ℕ) : ℝ) * petzFunctional M P Q
    simp
  | m + 1 => by
    change petzFunctional M (P ⊕ₘ repeatMat m P) (Q ⊕ₘ repeatMat m Q) = _
    rw [petzFunctional_directSum M hP hQ (isPD_repeatMat_aux hP m) (isPD_repeatMat_aux hQ m),
        petzFunctional_repeatMat M hP hQ m]
    push_cast; ring

/-- Multiplicity folding invariance of `petzFunctional M` across any `BlockTree`:
    `Φ_M(evalCompWeighted f, evalCompWeighted g) = Φ_M(evalFull f, evalFull g)`. -/
lemma BlockTree.petzFunctional_evalCompWeighted_eq_evalFull {s h : ℝ}
    (M : CircleTreeMatrixFunctional s h) :
    ∀ (T : BlockTree)
      (f g : ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
      (∀ ℓ, IsPD (f ℓ)) → (∀ ℓ, IsPD (g ℓ)) →
      petzFunctional M (T.evalCompWeighted f) (T.evalCompWeighted g) =
        petzFunctional M (T.evalFull f) (T.evalFull g)
  | .leaf d₀ m_mult _, f, g, hf, hg => by
    let k : ℝ := (m_mult + 1 : ℕ)
    have hk_pos : 0 < k := by dsimp only [k]; positivity
    let F₀ : Matrix (Fin d₀) (Fin d₀) ℂ := f ()
    let G₀ : Matrix (Fin d₀) (Fin d₀) ℂ := g ()
    have hF₀ : IsPD F₀ := hf ()
    have hG₀ : IsPD G₀ := hg ()
    change petzFunctional M ((k : ℂ) • F₀) ((k : ℂ) • G₀) =
      petzFunctional M (repeatMat m_mult F₀) (repeatMat m_mult G₀)
    rw [petzFunctional_repeatMat M hF₀ hG₀ m_mult]
    unfold petzFunctional
    rw [M.homog_pos hF₀ hG₀ hk_pos hk_pos]
    have hkh : k ^ (h * s) * k ^ (h * (1 - s)) = k ^ h := by
      rw [← Real.rpow_add hk_pos]
      congr 1; ring
    have hkh_pos : 0 < k ^ h := Real.rpow_pos_of_pos hk_pos h
    rw [hkh, matPosRpow_smul_pos (M.eval_psd hF₀ hG₀).1 hkh_pos (1 / h),
        ← Real.rpow_mul (le_of_lt hk_pos), mul_one_div_cancel (ne_of_gt M.hh_pos),
        Real.rpow_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  | .node L R, f, g, hf, hg => by
    change petzFunctional M
        (L.evalCompWeighted (fun i => f (Sum.inl i)) ⊕ₘ R.evalCompWeighted (fun j => f (Sum.inr j)))
        (L.evalCompWeighted (fun i => g (Sum.inl i)) ⊕ₘ R.evalCompWeighted (fun j => g (Sum.inr j))) =
      petzFunctional M
        (L.evalFull (fun i => f (Sum.inl i)) ⊕ₘ R.evalFull (fun j => f (Sum.inr j)))
        (L.evalFull (fun i => g (Sum.inl i)) ⊕ₘ R.evalFull (fun j => g (Sum.inr j)))
    rw [petzFunctional_directSum M
          (L.isPD_evalCompWeighted _ fun i => hf (Sum.inl i))
          (L.isPD_evalCompWeighted _ fun i => hg (Sum.inl i))
          (R.isPD_evalCompWeighted _ fun j => hf (Sum.inr j))
          (R.isPD_evalCompWeighted _ fun j => hg (Sum.inr j)),
        petzFunctional_directSum M
          (L.isPD_evalFull _ fun i => hf (Sum.inl i))
          (L.isPD_evalFull _ fun i => hg (Sum.inl i))
          (R.isPD_evalFull _ fun j => hf (Sum.inr j))
          (R.isPD_evalFull _ fun j => hg (Sum.inr j)),
        L.petzFunctional_evalCompWeighted_eq_evalFull M _ _
          (fun i => hf (Sum.inl i)) (fun i => hg (Sum.inl i)),
        R.petzFunctional_evalCompWeighted_eq_evalFull M _ _
          (fun j => hf (Sum.inr j)) (fun j => hg (Sum.inr j))]

private lemma isPD_matTensor_local {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : IsPD A) (hB : IsPD B) :
    IsPD (A ⊗ₘ B) := by
  let UA : Matrix (Fin d₁) (Fin d₁) ℂ := hA.1.eigenvectorUnitary.1
  let UB : Matrix (Fin d₂) (Fin d₂) ℂ := hB.1.eigenvectorUnitary.1
  have hUA : UA * UAᴴ = 1 := eigenvectorUnitary_mul_conj hA.1
  have hUB : UB * UBᴴ = 1 := eigenvectorUnitary_mul_conj hB.1
  let DA := Matrix.diagonal (fun a => ((hA.1.eigenvalues a : ℝ) : ℂ))
  let DB := Matrix.diagonal (fun b => ((hB.1.eigenvalues b : ℝ) : ℂ))
  have hsdA : A = UA * DA * UAᴴ := (spectral_decomp hA.1).symm
  have hsdB : B = UB * DB * UBᴴ := (spectral_decomp hB.1).symm
  refine ⟨isHermitian_matTensor hA.1 hB.1, fun v hv => ?_⟩
  let U_ab := UA ⊗ₘ UB
  have hUab_Uh : U_ab * U_abᴴ = 1 := by
    dsimp only [U_ab]
    rw [matTensor_conjTranspose, matTensor_mul, hUA, hUB, matTensor_one]
  let w : Fin (d₁ * d₂) → ℂ := U_abᴴ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hv0 : v = U_ab *ᵥ w := by dsimp only [w]; rw [mulVec_mulVec, hUab_Uh, one_mulVec]
    rw [hw0, mulVec_zero] at hv0
    exact hv hv0
  rcases Function.ne_iff.mp hw_ne with ⟨p₀, hp₀_ne⟩
  have hAB_sd : A ⊗ₘ B = U_ab * (DA ⊗ₘ DB) * U_abᴴ := by
    dsimp only [U_ab]
    conv_lhs => rw [hsdA, hsdB]
    rw [matTensor_conjTranspose, matTensor_mul, matTensor_mul]
  have hq_eq : vecQuad (A ⊗ₘ B) v = vecQuad (DA ⊗ₘ DB) w := by
    conv_lhs => rw [hAB_sd]
    exact vecQuad_conj U_ab (DA ⊗ₘ DB) v
  rw [hq_eq]
  have hD_diag : DA ⊗ₘ DB = Matrix.diagonal (fun p : Fin (d₁ * d₂) =>
      (((hA.1.eigenvalues (finProdFinEquiv.symm p).1 *
         hB.1.eigenvalues (finProdFinEquiv.symm p).2 : ℝ)) : ℂ)) := by
    ext p q
    rw [matTensor_apply]
    by_cases hpq : p = q
    · subst hpq; simp [DA, DB]
    · rw [diagonal_apply_ne _ hpq]
      have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
        fun h => hpq (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
      · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
          fun h2 => hne (Prod.ext h1 h2)
        dsimp only [DB]; rw [diagonal_apply_ne _ h2, mul_zero]
      · dsimp only [DA]; rw [diagonal_apply_ne _ h1, zero_mul]
  rw [hD_diag]
  unfold vecQuad
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  have hterm_re : ∀ p : Fin (d₁ * d₂),
      ((starRingEnd ℂ) (w p) *
        ((((hA.1.eigenvalues (finProdFinEquiv.symm p).1 *
            hB.1.eigenvalues (finProdFinEquiv.symm p).2 : ℝ)) : ℂ) * w p)).re =
      (hA.1.eigenvalues (finProdFinEquiv.symm p).1 *
        hB.1.eigenvalues (finProdFinEquiv.symm p).2) * Complex.normSq (w p) := by
    intro p
    set ev_p : ℝ := hA.1.eigenvalues (finProdFinEquiv.symm p).1 *
      hB.1.eigenvalues (finProdFinEquiv.symm p).2
    have h1 : (starRingEnd ℂ) (w p) * ((ev_p : ℂ) * w p) =
        (ev_p : ℂ) * (w p * (starRingEnd ℂ) (w p)) := by ring
    rw [h1, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.ofReal_re]
  simp_rw [hterm_re]
  refine Finset.sum_pos'
    (fun p _ => mul_nonneg
      (mul_nonneg (le_of_lt (hA.eigenvalues_pos _)) (le_of_lt (hB.eigenvalues_pos _)))
      (Complex.normSq_nonneg _))
    ⟨p₀, Finset.mem_univ p₀, mul_pos
      (mul_pos (hA.eigenvalues_pos _) (hB.eigenvalues_pos _))
      (Complex.normSq_pos.mpr hp₀_ne)⟩

private lemma isPD_matTensorPow_aux {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsPD P) :
    ∀ n : ℕ, IsPD (matTensorPow P n)
  | 0 => isPD_one 1
  | n + 1 => isPD_matTensor_local (isPD_matTensorPow_aux hP n) hP

/-- Multiplicativity of `petzFunctional M` under tensor product `⊗ₘ`. -/
lemma petzFunctional_matTensor {s h : ℝ} (M : CircleTreeMatrixFunctional s h)
    {d₁ d₂ : ℕ} {P₁ Q₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {P₂ Q₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hP₁ : IsPD P₁) (hQ₁ : IsPD Q₁) (hP₂ : IsPD P₂) (hQ₂ : IsPD Q₂) :
    petzFunctional M (P₁ ⊗ₘ P₂) (Q₁ ⊗ₘ Q₂) =
      petzFunctional M P₁ Q₁ * petzFunctional M P₂ Q₂ := by
  unfold petzFunctional
  rw [M.tensor_map hP₁ hQ₁ hP₂ hQ₂,
      matPosRpow_matTensor (M.eval_psd hP₁ hQ₁) (M.eval_psd hP₂ hQ₂) (1 / h),
      matTensor_trace]
  have him0 : ∀ {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ), (Matrix.trace (matPosRpow X (1 / h))).im = 0 := by
    intro k X
    have hH := isHermitian_matPosRpow X (1 / h)
    have htr : Matrix.trace (matPosRpow X (1 / h)) =
        ∑ i : Fin k, ((hH.eigenvalues i : ℝ) : ℂ) := by
      conv_lhs => rw [← matCFC_id hH]
      exact matCFC_trace hH _
    rw [htr, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => Complex.ofReal_im _
  rw [Complex.mul_re, him0 (M.eval P₁ Q₁), him0 (M.eval P₂ Q₂), mul_zero, sub_zero]

/-- For every `n ≥ 1`, `petzFunctional M (P^{⊗ n}) (Q^{⊗ n}) = (petzFunctional M P Q) ^ n`
    (proved directly from `n = 1` via unitary equivalence `1 * d = d`, avoiding any `0 ^ 0` gap!). -/
lemma petzFunctional_matTensorPow_pos {s h : ℝ} (M : CircleTreeMatrixFunctional s h)
    {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsPD P) (hQ : IsPD Q) :
    ∀ k : ℕ, petzFunctional M (matTensorPow P (k + 1)) (matTensorPow Q (k + 1)) =
      (petzFunctional M P Q) ^ (k + 1)
  | 0 => by
    change petzFunctional M ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ P)
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ Q) = (petzFunctional M P Q) ^ 1
    let e : Fin (1 * d) ≃ Fin d := finCongr (Nat.one_mul d)
    let W : Matrix (Fin (1 * d)) (Fin d) ℂ :=
      Matrix.of fun p i => if e p = i then 1 else 0
    have hWW : W * Wᴴ = 1 := by
      ext p₁ p₂
      simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (e p₁)]
      · simp only [↓reduceIte, one_mul]
        by_cases hp : p₁ = p₂
        · subst hp; simp
        · have hne : e p₂ ≠ e p₁ := fun h => hp (e.injective h.symm)
          simp [hp, hne, Matrix.one_apply_ne]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hWhW : Wᴴ * W = 1 := by
      ext i₁ i₂
      simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm i₁)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul]
        by_cases hi : i₁ = i₂
        · subst hi; simp
        · simp [hi, Matrix.one_apply_ne]
      · intro p _ hne
        have hne' : e p ≠ i₁ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [hne']
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hconj1 : ∀ A : Matrix (Fin d) (Fin d) ℂ,
        Wᴴ * ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ A) * W = A := by
      intro A
      ext i₁ i₂
      simp only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm i₂)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (e.symm i₁)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul, matTensor_apply]
          have hfst : ∀ i : Fin d, (finProdFinEquiv.symm (e.symm i)).1 = (0 : Fin 1) :=
            fun _ => Subsingleton.elim _ _
          have hsnd : ∀ i : Fin d, (finProdFinEquiv.symm (e.symm i)).2 = i := by
            intro i
            have hpair : finProdFinEquiv ((0 : Fin 1), i) = e.symm i := by
              apply Fin.ext
              simp [e]
            rw [← hpair, Equiv.symm_apply_apply]
          rw [hfst i₁, hfst i₂, hsnd i₁, hsnd i₂, Matrix.one_apply_eq, one_mul]
        · intro p _ hne
          have hne' : e p ≠ i₁ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
          simp [hne']
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro p _ hne
        have hne' : e p ≠ i₂ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [hne']
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hiso := petzFunctional_iso_conj M (Nat.one_mul d).symm
      (isPD_matTensor_local (isPD_one 1) hP) (isPD_matTensor_local (isPD_one 1) hQ) hWW hWhW
    rw [hconj1 P, hconj1 Q] at hiso
    rw [pow_one]
    exact hiso.symm
  | k + 1 => by
    change petzFunctional M (matTensorPow P (k + 1) ⊗ₘ P) (matTensorPow Q (k + 1) ⊗ₘ Q) = _
    rw [petzFunctional_matTensor M (isPD_matTensorPow_aux hP (k + 1))
          (isPD_matTensorPow_aux hQ (k + 1)) hP hQ,
        petzFunctional_matTensorPow_pos M hP hQ k]
    ring

/-- Multiplicativity of `Re Tr(P^s Q^{1 - s})` under `matTensorPow` for `n ≥ 1` (`d > 0`). -/
lemma trace_petz_matTensorPow_pos {d : ℕ} (hd : 0 < d)
    {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsPD P) (hQ : IsPD Q)
    (s q : ℝ) :
    ∀ n : ℕ,
      (Matrix.trace (matPosRpow (matTensorPow P n) s * matPosRpow (matTensorPow Q n) q)).re =
        ((Matrix.trace (matPosRpow P s * matPosRpow Q q)).re) ^ n
  | 0 => by
    change (Matrix.trace (matPosRpow (1 : Matrix (Fin 1) (Fin 1) ℂ) s *
        matPosRpow (1 : Matrix (Fin 1) (Fin 1) ℂ) q)).re = 1
    rw [matPosRpow_one_mat, matPosRpow_one_mat, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
    simp
  | n + 1 => by
    change (Matrix.trace (matPosRpow (matTensorPow P n ⊗ₘ P) s *
        matPosRpow (matTensorPow Q n ⊗ₘ Q) q)).re = _
    have hPn := isPD_matTensorPow_aux hP n
    have hQn := isPD_matTensorPow_aux hQ n
    rw [matPosRpow_matTensor hPn.isPSD hP.isPSD s,
        matPosRpow_matTensor hQn.isPSD hQ.isPSD q,
        matTensor_mul, matTensor_trace]
    have him1 := (trace_mul_isPD_pos_and_im_zero (pow_pos hd n)
      (isPD_matPosRpow hPn s) (isPD_matPosRpow hQn q)).2
    have him2 := (trace_mul_isPD_pos_and_im_zero hd
      (isPD_matPosRpow hP s) (isPD_matPosRpow hQ q)).2
    rw [Complex.mul_re, him1, him2, mul_zero, sub_zero,
        trace_petz_matTensorPow_pos hd hP hQ s q n, pow_succ]

/-- Elementary asymptotic lemma: for any `c > 0` and `α ≥ 0`,
    `(c * (n + 2)^α)^{1 / (n + 1)} → 1` as `n → ∞`. -/
lemma tendsto_const_mul_poly_nth_root_one {c α : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ =>
        (c * (((k + 2 : ℕ) : ℝ) ^ α)) ^ (1 / ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
  -- Express as `exp ((log c + α * log (k + 2)) / (k + 1))` and prove the exponent tends to `0`!
  have hfn_eq : (fun k : ℕ => (c * (((k + 2 : ℕ) : ℝ) ^ α)) ^ (1 / ((k + 1 : ℕ) : ℝ))) =
      fun k : ℕ => Real.exp ((Real.log c) * (1 / ((k + 1 : ℕ) : ℝ)) +
        α * (Real.log ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
    ext k
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_pos : 0 < c * (((k + 2 : ℕ) : ℝ) ^ α) :=
      mul_pos hc (Real.rpow_pos_of_pos hk2_pos α)
    rw [Real.rpow_def_of_pos hbase_pos,
        Real.log_mul (ne_of_gt hc) (ne_of_gt (Real.rpow_pos_of_pos hk2_pos α)),
        Real.log_rpow hk2_pos]
    congr 1; ring
  rw [hfn_eq, ← Real.exp_zero]
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  have ht1 : Tendsto (fun k : ℕ => (Real.log c) * (1 / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : (fun k : ℕ => (Real.log c) * (1 / ((k + 1 : ℕ) : ℝ))) =
        fun k : ℕ => (Real.log c) * (1 / ((k : ℝ) + 1)) := by
      ext k; push_cast; rfl
    rw [h2, ← mul_zero (Real.log c)]
    exact tendsto_const_nhds.mul h1
  -- Elementary squeeze `0 ≤ log (k + 2) / (k + 1) ≤ 4 * (1 / √(k + 1))` using `log u ≤ 2 * √u`!
  have ht_log : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have hlow : ∀ k : ℕ, 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      intro k
      have hk2_ge1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      exact div_nonneg (Real.log_nonneg hk2_ge1) (le_of_lt hk1_pos)
    have hhigh : ∀ k : ℕ,
        Real.log ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          4 * Real.sqrt (1 / ((k : ℝ) + 1)) := by
      intro k
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq2 : (Real.sqrt ((k + 2 : ℕ) : ℝ)) ^ 2 = ((k + 2 : ℕ) : ℝ) :=
        Real.sq_sqrt (le_of_lt hk2_pos)
      have hlog_le : Real.log ((k + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
        have h1 : Real.log ((k + 2 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((k + 2 : ℕ) : ℝ)) := by
          conv_lhs => rw [← hsq2, Real.log_pow]
          push_cast; rfl
        have h2 := real_log_le_sub_one (Real.sqrt_pos.mpr hk2_pos)
        linarith
      have hle_2k1 : ((k + 2 : ℕ) : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hsqrt_le : Real.sqrt ((k + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        have h := Real.sqrt_le_sqrt hle_2k1
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h
        exact h
      calc
        Real.log ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
            ≤ (4 * Real.sqrt ((k + 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt hk1_pos)
        _ = 4 * (Real.sqrt ((k + 1 : ℕ) : ℝ) / (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2) := by
              rw [Real.sq_sqrt (le_of_lt hk1_pos)]; ring
        _ = 4 * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
              have hs_ne : Real.sqrt ((k + 1 : ℕ) : ℝ) ≠ 0 :=
                ne_of_gt (Real.sqrt_pos.mpr hk1_pos)
              field_simp [hs_ne]
        _ = 4 * Real.sqrt (1 / ((k : ℝ) + 1)) := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
              push_cast; rfl
    have ht_upper : Tendsto (fun k : ℕ => 4 * Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun k : ℕ => Real.sqrt (1 / ((k : ℝ) + 1))) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rw [Real.sqrt_zero] at h2
      simpa using tendsto_const_nhds.mul h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_upper hlow hhigh
  have ht2 : Tendsto (fun k : ℕ => α * (Real.log ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ht_log
  simpa using ht1.add ht2

/-- **Theorem D-2 (Universal Petz Quasi-Relative Entropy Upper Bound Master Theorem)**:
    For EVERY `0 < s < 1`, `0 < h ≤ 1`, EVERY `M : CircleTreeMatrixFunctional s h` (WITHOUT
    assuming data-processing monotonicity!), EVERY dimension `d : ℕ`, and EVERY pair of strictly
    positive definite matrices `P, Q ∈ M_d(ℂ)`:
    `Φ_M(P, Q) := Re Tr(M(P, Q)^{1 / h}) ≤ Re Tr(P^s * Q^{1 - s})`. -/
theorem universal_petz_upper_bound {s h : ℝ}
    (M : CircleTreeMatrixFunctional s h)
    {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : IsPD P) (hQ : IsPD Q) :
    petzFunctional M P Q ≤
      (Matrix.trace (matPosRpow P s * matPosRpow Q (1 - s))).re := by
  by_cases hd0 : d = 0
  · subst hd0
    unfold petzFunctional
    simp [Matrix.trace]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hs_pos := M.hs_pos
    have hs_lt := M.hs_lt_one
    have hh_pos := M.hh_pos
    have hh_le := M.hh_le_one
    let q : ℝ := 1 - s
    have hsq : s + q = 1 := by dsimp only [q]; ring
    let Z : ℝ := (Matrix.trace (matPosRpow P s * matPosRpow Q q)).re
    have hZ_pos : 0 < Z :=
      (trace_mul_isPD_pos_and_im_zero hd_pos (isPD_matPosRpow hP s) (isPD_matPosRpow hQ q)).1
    have htrP_pos : 0 < (Matrix.trace P).re := by
      have h := (trace_mul_isPD_pos_and_im_zero hd_pos hP (isPD_one d)).1
      rwa [Matrix.mul_one] at h
    have htrQ_pos : 0 < (Matrix.trace Q).re := by
      have h := (trace_mul_isPD_pos_and_im_zero hd_pos hQ (isPD_one d)).1
      rwa [Matrix.mul_one] at h
    let T_PQ : ℝ := (Matrix.trace P).re ^ s * (Matrix.trace Q).re ^ q
    have hTPQ_pos : 0 < T_PQ :=
      mul_pos (Real.rpow_pos_of_pos htrP_pos s) (Real.rpow_pos_of_pos htrQ_pos q)
    -- Step 1: For every fixed grid count `J ≥ 1`, prove `Φ_M(P, Q) ≤ T_PQ^{1 / J} * Z^{1 - 1 / J}`
    -- by taking `n = k + 1 → ∞` over permutation-invariant block compressions!
    have hbound_J : ∀ J : ℕ, 1 ≤ J →
        petzFunctional M P Q ≤ T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ)) := by
      intro J hJ
      have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hJ)
      let c_J : ℝ := ((2 : ℝ) * (J : ℝ)) ^ (2 / h)
      have hcJ_pos : 0 < c_J := Real.rpow_pos_of_pos (by positivity) _
      let α_dim : ℝ := ((d ^ 2 : ℕ) : ℝ) * ((1 - h) / h)
      have hα_nn : 0 ≤ (1 - h) / h := div_nonneg (sub_nonneg.mpr hh_le) (le_of_lt hh_pos)
      -- For each `k : ℕ`, set `n = k + 1 ≥ 1` and fold `(ℂ^d)^{⊗ n}` via `symSubalg d n`!
      have hstep_n : ∀ k : ℕ,
          petzFunctional M P Q ≤
            ((c_J * (((k + 2 : ℕ) : ℝ) ^ α_dim)) ^ (1 / ((k + 1 : ℕ) : ℝ))) *
              (T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ))) := by
        intro k
        let n : ℕ := k + 1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        rcases exists_symSubalg_unitary_block_compression d n hd_pos with ⟨C, hcomp_le⟩
        let Pn := matTensorPow P n
        let Qn := matTensorPow Q n
        have hPn_pd : IsPD Pn := isPD_matTensorPow_aux hP n
        have hQn_pd : IsPD Qn := isPD_matTensorPow_aux hQ n
        have hPn_sym : Pn ∈ symSubalg d n := matTensorPow_mem_symSubalg P n
        have hQn_sym : Qn ∈ symSubalg d n := matTensorPow_mem_symSubalg Q n
        let f_P : ∀ ℓ : C.tree.LeafIdx, Matrix (Fin (C.tree.leafDim ℓ)) (Fin (C.tree.leafDim ℓ)) ℂ :=
          fun ℓ => (C.V_leaf ℓ)ᴴ * Pn * (C.V_leaf ℓ)
        let f_Q : ∀ ℓ : C.tree.LeafIdx, Matrix (Fin (C.tree.leafDim ℓ)) (Fin (C.tree.leafDim ℓ)) ℂ :=
          fun ℓ => (C.V_leaf ℓ)ᴴ * Qn * (C.V_leaf ℓ)
        have hfP_pd : ∀ ℓ, IsPD (f_P ℓ) := fun ℓ => isPD_isometry_conj hPn_pd (C.hV_iso ℓ)
        have hfQ_pd : ∀ ℓ, IsPD (f_Q ℓ) := fun ℓ => isPD_isometry_conj hQn_pd (C.hV_iso ℓ)
        let A_n := C.tree.evalCompWeighted f_P
        let B_n := C.tree.evalCompWeighted f_Q
        have hAn_pd : IsPD A_n := C.tree.isPD_evalCompWeighted f_P hfP_pd
        have hBn_pd : IsPD B_n := C.tree.isPD_evalCompWeighted f_Q hfQ_pd
        -- `petzFunctional M A_n B_n = (petzFunctional M P Q) ^ n`!
        have hΦ_An : petzFunctional M A_n B_n = (petzFunctional M P Q) ^ n := by
          dsimp only [A_n, B_n]
          rw [C.tree.petzFunctional_evalCompWeighted_eq_evalFull M f_P f_Q hfP_pd hfQ_pd,
              ← C.unitary_block_eq hPn_sym, ← C.unitary_block_eq hQn_sym,
              petzFunctional_iso_conj M C.hfullDim hPn_pd hQn_pd C.hWWh C.hWhW]
          exact petzFunctional_matTensorPow_pos M hP hQ k
        -- `Re Tr(A_n^s * B_n^q) = Z ^ n`!
        have hZ_An : (Matrix.trace (matPosRpow A_n s * matPosRpow B_n q)).re = Z ^ n := by
          dsimp only [A_n, B_n]
          rw [C.tree.trace_rpow_mul_evalCompWeighted_eq_evalFull f_P f_Q
                (fun ℓ => (hfP_pd ℓ).1) (fun ℓ => (hfQ_pd ℓ).1) hsq,
              ← C.unitary_block_eq hPn_sym, ← C.unitary_block_eq hQn_sym,
              trace_matPosRpow_mul_iso_conj C.hfullDim hPn_pd.1 hQn_pd.1 C.hWWh C.hWhW s q]
          exact trace_petz_matTensorPow_pos hd_pos hP hQ s q n
        -- `Re Tr A_n = (Re Tr P) ^ n` and `Re Tr B_n = (Re Tr Q) ^ n` via trace-preserving `C.compress`!
        have htr_pow : ∀ {X : Matrix (Fin d) (Fin d) ℂ} (hX : IsPD X),
            (Matrix.trace (matTensorPow X n)).re = ((Matrix.trace X).re) ^ n := by
          intro X hX
          rw [matTensorPow_trace]
          have him0 : (Matrix.trace X).im = 0 := by
            have h := (trace_mul_isPD_pos_and_im_zero hd_pos hX (isPD_one d)).2
            rwa [Matrix.mul_one] at h
          have hreal : Matrix.trace X = (((Matrix.trace X).re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [him0]
          conv_lhs => rw [hreal, ← Complex.ofReal_pow]
          exact Complex.ofReal_re _
        have htr_An : (Matrix.trace A_n).re = ((Matrix.trace P).re) ^ n := by
          have hc : A_n = C.compress.apply Pn := (C.compress_block_eq hPn_sym).symm
          rw [hc, C.compress.map_trace]
          exact htr_pow hP
        have htr_Bn : (Matrix.trace B_n).re = ((Matrix.trace Q).re) ^ n := by
          have hc : B_n = C.compress.apply Qn := (C.compress_block_eq hQn_sym).symm
          rw [hc, C.compress.map_trace]
          exact htr_pow hQ
        -- Apply `single_space_grid_petz_bound` on `L = C.tree.compDim`!
        have hgrid := single_space_grid_petz_bound M C.tree.compDim_pos hAn_pd hBn_pd hJ
        change petzFunctional M A_n B_n ≤
          c_J * ((C.tree.compDim : ℝ) ^ ((1 - h) / h)) *
            (((Matrix.trace A_n).re ^ s * (Matrix.trace B_n).re ^ q) ^ (1 / (J : ℝ))) *
            ((Matrix.trace (matPosRpow A_n s * matPosRpow B_n q)).re) ^ (1 - 1 / (J : ℝ)) at hgrid
        rw [hΦ_An, htr_An, htr_Bn, hZ_An] at hgrid
        -- Bound `(C.tree.compDim : ℝ) ^ ((1 - h) / h) ≤ ((k + 2 : ℕ) : ℝ) ^ α_dim`!
        have hdim_cast : (C.tree.compDim : ℝ) ≤ (((n + 1 : ℕ) ^ (d ^ 2) : ℕ) : ℝ) := by
          exact_mod_cast hcomp_le
        have hL_pow_le : (C.tree.compDim : ℝ) ^ ((1 - h) / h) ≤
            (((k + 2 : ℕ) : ℝ) ^ α_dim) := by
          have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hdim_cast hα_nn
          have heq : ((((n + 1 : ℕ) ^ (d ^ 2) : ℕ) : ℝ)) ^ ((1 - h) / h) =
              ((k + 2 : ℕ) : ℝ) ^ α_dim := by
            have hn1 : n + 1 = k + 2 := rfl
            rw [hn1, Nat.cast_pow, ← Real.rpow_natCast,
                ← Real.rpow_mul (Nat.cast_nonneg (k + 2))]
          rwa [heq] at h1
        have hTPQ_n : ((((Matrix.trace P).re ^ n) ^ s * ((Matrix.trace Q).re ^ n) ^ q)) ^
            (1 / (J : ℝ)) = (T_PQ ^ (1 / (J : ℝ))) ^ n := by
          rw [← Real.rpow_natCast (Matrix.trace P).re n,
              ← Real.rpow_natCast (Matrix.trace Q).re n,
              ← Real.rpow_mul (le_of_lt htrP_pos),
              ← Real.rpow_mul (le_of_lt htrQ_pos),
              mul_comm (n : ℝ) s, mul_comm (n : ℝ) q,
              Real.rpow_mul (le_of_lt htrP_pos),
              Real.rpow_mul (le_of_lt htrQ_pos),
              ← Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos htrP_pos s))
                (le_of_lt (Real.rpow_pos_of_pos htrQ_pos q)),
              ← Real.rpow_mul (le_of_lt hTPQ_pos),
              mul_comm (n : ℝ) (1 / (J : ℝ)),
              Real.rpow_mul (le_of_lt hTPQ_pos),
              Real.rpow_natCast]
        have hZ_n : (Z ^ n) ^ (1 - 1 / (J : ℝ)) = (Z ^ (1 - 1 / (J : ℝ))) ^ n := by
          rw [← Real.rpow_natCast Z n, ← Real.rpow_mul (le_of_lt hZ_pos),
              mul_comm (n : ℝ) _, Real.rpow_mul (le_of_lt hZ_pos), Real.rpow_natCast]
        rw [hTPQ_n, hZ_n] at hgrid
        have hpow_n_le : (petzFunctional M P Q) ^ n ≤
            (c_J * (((k + 2 : ℕ) : ℝ) ^ α_dim)) *
              (T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ))) ^ n := by
          rw [mul_pow]
          have hm1 : c_J * ((C.tree.compDim : ℝ) ^ ((1 - h) / h)) ≤
              c_J * (((k + 2 : ℕ) : ℝ) ^ α_dim) :=
            mul_le_mul_of_nonneg_left hL_pow_le (le_of_lt hcJ_pos)
          have hm2 := mul_le_mul_of_nonneg_right hm1
            (mul_nonneg (pow_nonneg (le_of_lt (Real.rpow_pos_of_pos hTPQ_pos (1 / (J : ℝ)))) n)
              (pow_nonneg (le_of_lt (Real.rpow_pos_of_pos hZ_pos (1 - 1 / (J : ℝ)))) n))
          linarith
        -- Extract `n`-th root (`1 / (n : ℝ)`)!
        have hΦ_nn : 0 ≤ petzFunctional M P Q := petzFunctional_nonneg M P Q
        have hroot := Real.rpow_le_rpow (pow_nonneg hΦ_nn n) hpow_n_le
          (le_of_lt (div_pos zero_lt_one hn_pos))
        have hlhs_rt : ((petzFunctional M P Q) ^ n) ^ (1 / (n : ℝ)) = petzFunctional M P Q := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hΦ_nn,
              mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]
        have hrhs_base_nn : 0 ≤ T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ)) :=
          mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hTPQ_pos _))
            (le_of_lt (Real.rpow_pos_of_pos hZ_pos _))
        have hrhs_rt :
            ((c_J * (((k + 2 : ℕ) : ℝ) ^ α_dim)) *
              (T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ))) ^ n) ^ (1 / (n : ℝ)) =
            ((c_J * (((k + 2 : ℕ) : ℝ) ^ α_dim)) ^ (1 / (n : ℝ))) *
              (T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ))) := by
          have hc_poly_nn : 0 ≤ c_J * (((k + 2 : ℕ) : ℝ) ^ α_dim) :=
            mul_nonneg (le_of_lt hcJ_pos) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          rw [Real.mul_rpow hc_poly_nn (pow_nonneg hrhs_base_nn n),
              ← Real.rpow_natCast (T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ))) n,
              ← Real.rpow_mul hrhs_base_nn,
              mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]
        rwa [hlhs_rt, hrhs_rt] at hroot
      have ht_lim : Tendsto
          (fun k : ℕ => ((c_J * (((k + 2 : ℕ) : ℝ) ^ α_dim)) ^ (1 / ((k + 1 : ℕ) : ℝ))) *
            (T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ))))
          atTop (𝓝 (T_PQ ^ (1 / (J : ℝ)) * Z ^ (1 - 1 / (J : ℝ)))) := by
        simpa using (tendsto_const_mul_poly_nth_root_one hcJ_pos).mul tendsto_const_nhds
      exact ge_of_tendsto ht_lim (Eventually.of_forall hstep_n)
    -- Step 2: Send `J = m + 1 → ∞` so `1 / J → 0` and `1 - 1 / J → 1`!
    have ht_inv : Tendsto (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ))) = fun m : ℕ => 1 / ((m : ℝ) + 1) := by
        ext m; push_cast; rfl
      rwa [h2]
    have ht_J : Tendsto
        (fun m : ℕ => T_PQ ^ (1 / (((m + 1 : ℕ) : ℝ))) * Z ^ (1 - 1 / (((m + 1 : ℕ) : ℝ))))
        atTop (𝓝 Z) := by
      have h1 : Tendsto (fun m : ℕ => T_PQ ^ (1 / (((m + 1 : ℕ) : ℝ)))) atTop (𝓝 (T_PQ ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow (ne_of_gt hTPQ_pos)).tendsto.comp ht_inv
      have h2 : Tendsto (fun m : ℕ => 1 - 1 / (((m + 1 : ℕ) : ℝ))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub ht_inv
      have h3 : Tendsto (fun m : ℕ => Z ^ (1 - 1 / (((m + 1 : ℕ) : ℝ)))) atTop (𝓝 (Z ^ (1 - (0 : ℝ)))) :=
        (Real.continuousAt_const_rpow (ne_of_gt hZ_pos)).tendsto.comp h2
      have hprod := h1.mul h3
      simpa using hprod
    exact ge_of_tendsto ht_J (Eventually.of_forall fun m => hbound_J (m + 1) (Nat.le_add_left 1 m))

end CatalystCenterPetz
