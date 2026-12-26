module

public import CatalystCenterPetz.FixedPointCommutant
public import CatalystCenterPetz.CatalystCenterReduction
public import CatalystCenterPetz.UniversalPetzBound

/-!
# Stinespring Operator Domination and Equivalence of Slotwise Loewner Monotonicity with Global CPTP Data Processing

This module formalizes Pillar II-2 of the unified operator-algebraic theory of quantum statistical
experiments:

1. **Stinespring Isometry Operator Domination Inequality (Theorem E)**:
   - For ANY bipartite positive semidefinite matrix `M ∈ M_{d_out · d_env}(ℂ)`,
     `M ≼ₗ d_out • (Tr_env(M) ⊗ₘ 1_{d_env})` (`bipartite_partialTraceRight_loewner_domination`).
   - Specializing to `M = V * X * Vᴴ` for any Stinespring isometry `Vᴴ * V = 1` and `X ≽ 0` yields
     `V * X * Vᴴ ≼ₗ d_out • (Tr_env(V * X * Vᴴ) ⊗ₘ 1_{d_env})`
     (`stinespring_isometry_loewner_domination`).
2. **Choi-Rank-Bounded Stinespring Isometry (`exists_choi_stinespring_isometry`)**:
   - Spectral decomposition of the positive semidefinite Choi matrix constructs an explicit
     Stinespring isometry with environment dimension `r = d₁ * d₂` for ANY `Ψ : CPTPMap d₁ d₂`
     (eliminating exponential Kraus-rank growth under `N`-fold tensor powers!).
3. **Slotwise Loewner Monotonicity `↔` Global Common `CPTPMap` Data Processing (Theorem F)**:
   - For any nonnegative, jointly unitarily invariant experiment functional `F` on positive
     definite experiments that is additive on direct sums, multiplicative on tensor products, and
     homogeneous of normalized nonnegative power weights `(w_i)_{i ∈ Fin h}` (`w_i ≥ 0`,
     `∑_i w_i = 1`), `slotwise_loewner_mono_iff_cptp_data_processing` proves the exact equivalence
     between slotwise Loewner monotonicity and monotonicity under every common physical channel
     `Φ : CPTPMap d₁ d₂` (without requiring any topological continuity hypothesis on `F`!).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace CatalystCenterPetz

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate

/-! ## 1. Theorem E — Bipartite Partial-Trace and Stinespring Operator Domination -/

/-- Bimodule property of `partialTraceRight` under left-system operators `A ⊗ₘ 1` and `B ⊗ₘ 1`. -/
lemma partialTraceRight_mul_tensor_one {d_out d_env : ℕ}
    (A B : Matrix (Fin d_out) (Fin d_out) ℂ)
    (Z : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ) :
    partialTraceRight d_out d_env
      ((A ⊗ₘ (1 : Matrix (Fin d_env) (Fin d_env) ℂ)) * Z *
        (B ⊗ₘ (1 : Matrix (Fin d_env) (Fin d_env) ℂ))) =
    A * partialTraceRight d_out d_env Z * B := by
  ext i₁ i₂
  simp only [partialTraceRight, Matrix.of_apply, Matrix.mul_apply, matTensor_apply]
  trans (∑ b : Fin d_env, ∑ x₂ : Fin d_out,
    (∑ x₁ : Fin d_out, A i₁ x₁ * Z (finProdFinEquiv (x₁, b)) (finProdFinEquiv (x₂, b))) * B x₂ i₂)
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [finProdFinEquiv.symm_apply_apply (i₁, b), finProdFinEquiv.symm_apply_apply (i₂, b)]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [finProdFinEquiv.symm_apply_apply (x₂, b), Matrix.one_apply_eq, mul_one]
      congr 1
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [finProdFinEquiv.symm_apply_apply (x₁, b), Matrix.one_apply_eq, mul_one]
      · intro b' _ hne
        rw [finProdFinEquiv.symm_apply_apply (x₁, b'),
            Matrix.one_apply_ne (Ne.symm hne), mul_zero, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ b))
    · intro b' _ hne
      rw [finProdFinEquiv.symm_apply_apply (x₂, b'), Matrix.one_apply_ne hne, mul_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ b))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [← Finset.sum_mul, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun x₁ _ => (Finset.mul_sum _ _ _).symm

/-- `partialTraceRight d_out d_env` preserves strict positive definiteness whenever `0 < d_env`. -/
lemma isPD_partialTraceRight {d_out d_env : ℕ} (hdenv : 0 < d_env)
    {M : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ} (hM : IsPD M) :
    IsPD (partialTraceRight d_out d_env M) := by
  have hpsd : IsPSD (partialTraceRight d_out d_env M) := by
    rw [← partialTraceRightCPTP_apply]
    exact (partialTraceRightCPTP d_out d_env).map_psd hM.isPSD
  refine ⟨hpsd.1, fun u hu => ?_⟩
  rw [← partialTraceRightCPTP_apply]
  unfold CPTPMap.apply
  rw [vecQuad_sum, Complex.re_sum]
  let b₀ : Fin d_env := ⟨0, hdenv⟩
  have hKb₀_u : (partialTraceRightKraus d_out d_env b₀)ᴴ *ᵥ u ≠ 0 := by
    intro h0
    apply hu
    ext i
    have hi := congrFun h0 (finProdFinEquiv (i, b₀))
    simp only [mulVec, dotProduct, conjTranspose_apply, partialTraceRightKraus,
      Matrix.of_apply, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro i' _ hne
      have hp_ne : finProdFinEquiv (i, b₀) ≠ finProdFinEquiv (i', b₀) :=
        fun h => hne (Prod.mk.inj (finProdFinEquiv.injective h)).1.symm
      simp [hp_ne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  refine Finset.sum_pos'
    (fun b _ => (hM.isPSD.conj (partialTraceRightKraus d_out d_env b)).2 u)
    ⟨b₀, Finset.mem_univ b₀, ?_⟩
  rw [vecQuad_conj (partialTraceRightKraus d_out d_env b₀) M u]
  exact hM.2 _ hKb₀_u

/-- Every positive semidefinite matrix `W` is Loewner-dominated by `(Re Tr W) • 1`. -/
lemma loewner_le_trace_smul_one_of_isPSD {D : ℕ} {W : Matrix (Fin D) (Fin D) ℂ}
    (hW : IsPSD W) :
    W ≼ₗ (((Matrix.trace W).re : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
  let t : ℝ := (Matrix.trace W).re
  have htr : t = ∑ p : Fin D, hW.1.eigenvalues p := by
    dsimp only [t]
    conv_lhs => rw [← matCFC_id hW.1]
    rw [matCFC_trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ => Complex.ofReal_re _
  have hdiff : ((t : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) - W =
      matCFC hW.1 (fun x => t - x) := by
    have h1 : ((t : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) = matCFC hW.1 (fun _ => t) := by
      rw [← matCFC_const_one hW.1]
      unfold matCFC
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext p q
      by_cases hpq : p = q <;> simp [hpq]
    have h2 : W = matCFC hW.1 (fun x => x) := (matCFC_id hW.1).symm
    rw [congrArg₂ (· - ·) h1 h2, matCFC_sub]
  rw [LoewnerLE, hdiff]
  refine isPSD_matCFC hW.1 fun p => ?_
  have hle : hW.1.eigenvalues p ≤ t := by
    rw [htr]
    exact Finset.single_le_sum (fun q _ => hW.eigenvalues_nonneg q) (Finset.mem_univ p)
  linarith

/-- Strict positive-definite core of Theorem E: for `0 < d_out`, `0 < d_env`, and `IsPD M`,
    `M ≼ₗ d_out • (partialTraceRight d_out d_env M ⊗ₘ 1_{d_env})`. -/
lemma bipartite_partialTraceRight_loewner_pd {d_out d_env : ℕ}
    (hdout : 0 < d_out) (hdenv : 0 < d_env)
    {M : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ} (hM : IsPD M) :
    M ≼ₗ ((d_out : ℝ) : ℂ) •
      (partialTraceRight d_out d_env M ⊗ₘ (1 : Matrix (Fin d_env) (Fin d_env) ℂ)) := by
  let _ := hdout
  let Y : Matrix (Fin d_out) (Fin d_out) ℂ := partialTraceRight d_out d_env M
  have hY_pd : IsPD Y := isPD_partialTraceRight hdenv hM
  let S : Matrix (Fin d_out) (Fin d_out) ℂ := matPosRpow Y (1 / 2)
  let S_inv : Matrix (Fin d_out) (Fin d_out) ℂ := matPosRpow Y (-(1 / 2))
  have hS_H : S.IsHermitian := isHermitian_matPosRpow Y (1 / 2)
  have hSinv_H : S_inv.IsHermitian := isHermitian_matPosRpow Y (-(1 / 2))
  have hS_mul_inv : S * S_inv = 1 := self_mul_matPosRpow_neg hY_pd (1 / 2)
  have hinv_mul_S : S_inv * S = 1 := matPosRpow_neg_mul_self hY_pd (1 / 2)
  have hS2 : S * S = Y := matPosRpow_half_sq_of_isPSD hY_pd.isPSD
  have hwhiten_Y : S_inv * Y * S_inv = 1 := by
    calc
      S_inv * Y * S_inv = (S_inv * S) * (S * S_inv) := by
        rw [← hS2]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_mul_S, hS_mul_inv, Matrix.mul_one]
  let I_env : Matrix (Fin d_env) (Fin d_env) ℂ := 1
  let A_inv : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ := S_inv ⊗ₘ I_env
  let A_pos : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ := S ⊗ₘ I_env
  have hAinv_H : A_invᴴ = A_inv := by
    dsimp only [A_inv, I_env]
    rw [matTensor_conjTranspose, hSinv_H.eq, conjTranspose_one]
  have hApos_H : A_posᴴ = A_pos := by
    dsimp only [A_pos, I_env]
    rw [matTensor_conjTranspose, hS_H.eq, conjTranspose_one]
  let W : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ := A_inv * M * A_inv
  have hW_psd : IsPSD W := by
    have h := hM.isPSD.conj A_inv
    rwa [hAinv_H] at h
  have hW_tr : (Matrix.trace W).re = (d_out : ℝ) := by
    rw [← trace_partialTraceRight W]
    dsimp only [W, A_inv, I_env]
    rw [partialTraceRight_mul_tensor_one S_inv S_inv M]
    change (Matrix.trace (S_inv * Y * S_inv)).re = (d_out : ℝ)
    rw [hwhiten_Y, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have hW_dom : W ≼ₗ ((d_out : ℝ) : ℂ) • (1 : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ) := by
    have h := loewner_le_trace_smul_one_of_isPSD hW_psd
    rwa [hW_tr] at h
  have hconj := hW_dom.conj A_pos
  rw [hApos_H] at hconj
  have hlhs_rec : A_pos * W * A_pos = M := by
    dsimp only [W, A_pos, A_inv, I_env]
    calc
      (S ⊗ₘ (1 : Matrix (Fin d_env) (Fin d_env) ℂ)) *
          ((S_inv ⊗ₘ 1) * M * (S_inv ⊗ₘ 1)) * (S ⊗ₘ 1)
          = ((S ⊗ₘ 1) * (S_inv ⊗ₘ 1)) * M * ((S_inv ⊗ₘ 1) * (S ⊗ₘ 1)) := by
            simp only [Matrix.mul_assoc]
      _ = M := by
            rw [matTensor_mul, matTensor_mul, hS_mul_inv, hinv_mul_S, Matrix.mul_one,
                matTensor_one, Matrix.one_mul, Matrix.mul_one]
  have hrhs_rec : A_pos * (((d_out : ℝ) : ℂ) •
      (1 : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ)) * A_pos =
      ((d_out : ℝ) : ℂ) • (Y ⊗ₘ I_env) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    dsimp only [A_pos, I_env]
    rw [matTensor_mul, hS2, Matrix.mul_one]
  rwa [hlhs_rec, hrhs_rec] at hconj

/-- **General Bipartite Partial-Trace Loewner Domination Theorem**:
    For ANY dimensions `d_out, d_env : ℕ` and ANY positive semidefinite bipartite matrix
    `M ∈ M_{d_out · d_env}(ℂ)` (without requiring invertibility of `Tr_env(M)`!),
    `M ≼ₗ d_out • (partialTraceRight d_out d_env M ⊗ₘ 1_{d_env})`. -/
theorem bipartite_partialTraceRight_loewner_domination {d_out d_env : ℕ}
    {M : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ} (hM : IsPSD M) :
    M ≼ₗ ((d_out : ℝ) : ℂ) •
      (partialTraceRight d_out d_env M ⊗ₘ (1 : Matrix (Fin d_env) (Fin d_env) ℂ)) := by
  by_cases hdout0 : d_out = 0
  · subst hdout0
    refine ⟨by ext p; exact Fin.elim0 (Nat.zero_mul d_env ▸ p), fun v => ?_⟩
    have hv0 : v = 0 := by ext p; exact Fin.elim0 (Nat.zero_mul d_env ▸ p)
    rw [hv0]; unfold vecQuad; simp
  · by_cases hdenv0 : d_env = 0
    · subst hdenv0
      refine ⟨by ext p; exact Fin.elim0 (Nat.mul_zero d_out ▸ p), fun v => ?_⟩
      have hv0 : v = 0 := by ext p; exact Fin.elim0 (Nat.mul_zero d_out ▸ p)
      rw [hv0]; unfold vecQuad; simp
    · have hdout : 0 < d_out := Nat.pos_of_ne_zero hdout0
      have hdenv : 0 < d_env := Nat.pos_of_ne_zero hdenv0
      have hY_psd : IsPSD (partialTraceRight d_out d_env M) := by
        rw [← partialTraceRightCPTP_apply]
        exact (partialTraceRightCPTP d_out d_env).map_psd hM
      have hRHS_psd : IsPSD (((d_out : ℝ) : ℂ) •
          (partialTraceRight d_out d_env M ⊗ₘ (1 : Matrix (Fin d_env) (Fin d_env) ℂ))) :=
        (isPSD_matTensor_one hY_psd).smul_real (Nat.cast_nonneg d_out)
      refine ⟨hRHS_psd.1.sub hM.1, fun v => ?_⟩
      let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
      have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp only [ε]; positivity
      have hε_tendsto : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      let I_bi : Matrix (Fin (d_out * d_env)) (Fin (d_out * d_env)) ℂ := 1
      let I_out : Matrix (Fin d_out) (Fin d_out) ℂ := 1
      let I_env : Matrix (Fin d_env) (Fin d_env) ℂ := 1
      have hstep_k : ∀ k : ℕ,
          0 ≤ (vecQuad (((d_out : ℝ) : ℂ) • (partialTraceRight d_out d_env M ⊗ₘ I_env) - M) v).re +
                ε k * (((d_out : ℝ) * (d_env : ℝ) - 1) * (vecQuad I_bi v).re) := by
        intro k
        let M_k := M + ((ε k : ℝ) : ℂ) • I_bi
        have hMk_pd : IsPD M_k := by
          refine ⟨hM.1.add ((isPSD_one _).smul_real (le_of_lt (hε_pos k))).1, fun u hu => ?_⟩
          dsimp only [M_k]
          rw [vecQuad_add, Complex.add_re, vecQuad_smul_real]
          exact add_pos_of_nonneg_of_pos (hM.2 u) (mul_pos (hε_pos k) ((isPD_one _).2 u hu))
        have hdom_k := (bipartite_partialTraceRight_loewner_pd hdout hdenv hMk_pd).2 v
        have hptr_k : partialTraceRight d_out d_env M_k =
            partialTraceRight d_out d_env M + (((ε k * (d_env : ℝ) : ℝ)) : ℂ) • I_out := by
          dsimp only [M_k, I_bi, I_out]
          rw [← partialTraceRightCPTP_apply, CPTPMap.apply_add, CPTPMap.apply_smul,
              partialTraceRightCPTP_apply, ← matTensor_one d_out d_env,
              partialTraceRightCPTP_apply, partialTraceRight_matTensor,
              Matrix.trace_one, Fintype.card_fin, smul_smul]
          congr 2
          push_cast; rfl
        have hdiff_k : ((d_out : ℝ) : ℂ) • (partialTraceRight d_out d_env M_k ⊗ₘ I_env) - M_k =
            (((d_out : ℝ) : ℂ) • (partialTraceRight d_out d_env M ⊗ₘ I_env) - M) +
              (((ε k * ((d_out : ℝ) * (d_env : ℝ) - 1) : ℝ)) : ℂ) • I_bi := by
          rw [hptr_k, matTensor_add_left]
          have hsmul_ten : ((((ε k * (d_env : ℝ) : ℝ)) : ℂ) • I_out) ⊗ₘ I_env =
              (((ε k * (d_env : ℝ) : ℝ)) : ℂ) • I_bi := by
            dsimp only [I_out, I_env, I_bi]
            rw [← matTensor_one d_out d_env]
            ext p q
            simp only [matTensor_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
          rw [hsmul_ten, smul_add, smul_smul]
          dsimp only [M_k]
          ext p q
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
        rw [hdiff_k, vecQuad_add, Complex.add_re, vecQuad_smul_real] at hdom_k
        linarith
      have ht_lim : Tendsto
          (fun k : ℕ =>
            (vecQuad (((d_out : ℝ) : ℂ) • (partialTraceRight d_out d_env M ⊗ₘ I_env) - M) v).re +
              ε k * (((d_out : ℝ) * (d_env : ℝ) - 1) * (vecQuad I_bi v).re))
          atTop
          (𝓝 ((vecQuad (((d_out : ℝ) : ℂ) •
            (partialTraceRight d_out d_env M ⊗ₘ I_env) - M) v).re)) := by
        have h1 : Tendsto
            (fun k : ℕ => ε k * (((d_out : ℝ) * (d_env : ℝ) - 1) * (vecQuad I_bi v).re))
            atTop (𝓝 0) := by
          simpa using hε_tendsto.mul tendsto_const_nhds
        simpa using tendsto_const_nhds.add h1
      exact ge_of_tendsto ht_lim (Eventually.of_forall hstep_k)

/-- **Theorem E (`stinespring_isometry_loewner_domination`)**:
    Let `V : Matrix (Fin (d_out * d_env)) (Fin d_in) ℂ` be a Stinespring isometry (`Vᴴ * V = 1`)
    and `X ∈ M_{d_in}(ℂ)` be any positive semidefinite matrix (`IsPSD X`), with marginal output
    `Y = partialTraceRight d_out d_env (V * X * Vᴴ)`. Then:
    `V * X * Vᴴ ≼ₗ d_out • (Y ⊗ₘ 1_{d_env})`. -/
theorem stinespring_isometry_loewner_domination {d_in d_out d_env : ℕ}
    (V : Matrix (Fin (d_out * d_env)) (Fin d_in) ℂ) (_hV : Vᴴ * V = 1)
    {X : Matrix (Fin d_in) (Fin d_in) ℂ} (hX : IsPSD X) :
    V * X * Vᴴ ≼ₗ ((d_out : ℝ) : ℂ) •
      (partialTraceRight d_out d_env (V * X * Vᴴ) ⊗ₘ (1 : Matrix (Fin d_env) (Fin d_env) ℂ)) :=
  bipartite_partialTraceRight_loewner_domination (hX.conj V)

/-! ## 2. Choi-Rank-Bounded Stinespring Isometry and Repeat-Tensor Unitary Equivalence -/

/-- Unnormalized maximally entangled vector `Ω = ∑ x : Fin d, |x⟩ ⊗ |x⟩` on `ℂ^d ⊗ ℂ^d`. -/
def maxEntVec (d : ℕ) : Fin (d * d) → ℂ :=
  fun p => if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2 then 1 else 0

/-- Unnormalized maximally entangled rank-one positive semidefinite matrix `|Ω⟩⟨Ω|`. -/
def maxEntMat (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  Matrix.of fun p q => maxEntVec d p * star (maxEntVec d q)

lemma isPSD_maxEntMat (d : ℕ) : IsPSD (maxEntMat d) := by
  refine ⟨?_, fun v => ?_⟩
  · ext p q
    simp only [maxEntMat, conjTranspose_apply, Matrix.of_apply, star_mul', star_star]
    exact mul_comm _ _
  · have hq : (vecQuad (maxEntMat d) v).re =
        Complex.normSq (∑ p : Fin (d * d), star (maxEntVec d p) * v p) := by
      unfold vecQuad maxEntMat
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.star_apply]
      have hfactor :
          (∑ p : Fin (d * d), star (v p) *
            ∑ q : Fin (d * d), (maxEntVec d p * star (maxEntVec d q)) * v q) =
          star (∑ p : Fin (d * d), star (maxEntVec d p) * v p) *
            (∑ q : Fin (d * d), star (maxEntVec d q) * v q) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [star_mul', star_star]
        ring
      rw [hfactor, RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.ofReal_re]
    rw [hq]
    exact Complex.normSq_nonneg _

/-- Choi matrix `((id_{d₁} ⊗ Ψ)(|Ω⟩⟨Ω|)) ∈ M_{d₁ · d₂}(ℂ)` of a channel `Ψ : CPTPMap d₁ d₂`. -/
def choiMatrix {d₁ d₂ : ℕ} (Ψ : CPTPMap d₁ d₂) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  ((CPTPMap.id d₁).tensor Ψ).apply (maxEntMat d₁)

lemma isPSD_choiMatrix {d₁ d₂ : ℕ} (Ψ : CPTPMap d₁ d₂) :
    IsPSD (choiMatrix Ψ) :=
  ((CPTPMap.id d₁).tensor Ψ).map_psd (isPSD_maxEntMat d₁)

lemma choiMatrix_apply {d₁ d₂ : ℕ} (Ψ : CPTPMap d₁ d₂)
    (x₁ x₂ : Fin d₁) (y₁ y₂ : Fin d₂) :
    choiMatrix Ψ (finProdFinEquiv (x₁, y₁)) (finProdFinEquiv (x₂, y₂)) =
      ∑ γ : Fin Ψ.r, Ψ.K γ y₁ x₁ * star (Ψ.K γ y₂ x₂) := by
  have he12 : ∀ (a : Fin d₁) (b : Fin d₂),
      (@finProdFinEquiv d₁ d₂).symm ((@finProdFinEquiv d₁ d₂) (a, b)) = (a, b) :=
    fun a b => (@finProdFinEquiv d₁ d₂).symm_apply_apply (a, b)
  have he11 : ∀ (a b : Fin d₁),
      (@finProdFinEquiv d₁ d₁).symm ((@finProdFinEquiv d₁ d₁) (a, b)) = (a, b) :=
    fun a b => (@finProdFinEquiv d₁ d₁).symm_apply_apply (a, b)
  unfold choiMatrix CPTPMap.apply CPTPMap.tensor CPTPMap.id
  rw [Matrix.sum_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun γ _ => ?_
  let K_γ := Ψ.K ((@finProdFinEquiv 1 Ψ.r).symm ((@finProdFinEquiv 1 Ψ.r) ((0 : Fin 1), γ))).2
  change (matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K_γ * maxEntMat d₁ *
      (matTensorRect (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K_γ)ᴴ)
      (finProdFinEquiv (x₁, y₁)) (finProdFinEquiv (x₂, y₂)) =
    Ψ.K γ y₁ x₁ * star (Ψ.K γ y₂ x₂)
  have hKγ : K_γ = Ψ.K γ := by
    dsimp only [K_γ]
    rw [(@finProdFinEquiv 1 Ψ.r).symm_apply_apply ((0 : Fin 1), γ)]
  rw [hKγ]
  simp only [Matrix.mul_apply, conjTranspose_apply, matTensorRect, maxEntMat, maxEntVec,
    Matrix.of_apply]
  rw [he12 x₁ y₁, he12 x₂ y₂]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₂]
  · rw [Finset.sum_eq_single x₂]
    · rw [he11 x₂ x₂]
      simp only [↓reduceIte, Matrix.one_apply_eq, one_mul, star_one, mul_one]
      congr 1
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₁]
        · rw [he11 x₁ x₁]
          simp only [↓reduceIte, Matrix.one_apply_eq, one_mul, mul_one]
        · intro u _ hne
          rw [he11 x₁ u]
          simp only [Ne.symm hne, ↓reduceIte, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ x₁))
      · intro u _ hne
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [he11 u v]
        simp only [Matrix.one_apply_ne (Ne.symm hne), zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ x₁))
    · intro u _ hne
      rw [he11 x₂ u]
      simp only [Ne.symm hne, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ x₂))
  · intro u _ hne
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [he11 u v]
    simp only [Matrix.one_apply_ne (Ne.symm hne), zero_mul, star_zero, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ x₂))

/-- **Choi-Rank-Bounded Stinespring Isometry Theorem**:
    Every finite-Kraus channel `Ψ : CPTPMap d₁ d₂` (regardless of how large its raw Kraus count
    `Ψ.r` is!) admits a Stinespring isometry `V : Matrix (Fin (d₂ * (d₁ * d₂))) (Fin d₁) ℂ`
    with environment dimension `d_env = d₁ * d₂` satisfying `Vᴴ * V = 1` and
    `∀ ρ, partialTraceRight d₂ (d₁ * d₂) (V * ρ * Vᴴ) = Ψ.apply ρ`. -/
theorem exists_choi_stinespring_isometry {d₁ d₂ : ℕ} (Ψ : CPTPMap d₁ d₂) :
    ∃ V : Matrix (Fin (d₂ * (d₁ * d₂))) (Fin d₁) ℂ,
      Vᴴ * V = 1 ∧
      ∀ ρ : Matrix (Fin d₁) (Fin d₁) ℂ,
        partialTraceRight d₂ (d₁ * d₂) (V * ρ * Vᴴ) = Ψ.apply ρ := by
  let C := choiMatrix Ψ
  have hC : IsPSD C := isPSD_choiMatrix Ψ
  let U_C : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := hC.1.eigenvectorUnitary.1
  let ev : Fin (d₁ * d₂) → ℝ := hC.1.eigenvalues
  have hsd : U_C * Matrix.diagonal (fun μ => ((ev μ : ℝ) : ℂ)) * U_Cᴴ = C :=
    spectral_decomp hC.1
  let K_choi : Fin (d₁ * d₂) → Matrix (Fin d₂) (Fin d₁) ℂ := fun μ =>
    Matrix.of fun y x => ((Real.sqrt (ev μ) : ℝ) : ℂ) * U_C (finProdFinEquiv (x, y)) μ
  -- Fundamental inner-product identity:
  -- `∑ μ, K_choi μ y₁ x₁ * star (K_choi μ y₂ x₂) = C (x₁, y₁) (x₂, y₂)`!
  have hK_choi_sum : ∀ (x₁ x₂ : Fin d₁) (y₁ y₂ : Fin d₂),
      (∑ μ : Fin (d₁ * d₂), K_choi μ y₁ x₁ * star (K_choi μ y₂ x₂)) =
        C (finProdFinEquiv (x₁, y₁)) (finProdFinEquiv (x₂, y₂)) := by
    intro x₁ x₂ y₁ y₂
    have hentry := congrFun (congrFun hsd (finProdFinEquiv (x₁, y₁))) (finProdFinEquiv (x₂, y₂))
    rw [← hentry, Matrix.mul_apply]
    simp only [K_choi, Matrix.of_apply, Matrix.mul_diagonal, conjTranspose_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [star_mul', RCLike.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (ev μ) : ℝ) : ℂ) * ((Real.sqrt (ev μ) : ℝ) : ℂ) =
        ((ev μ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hC.eigenvalues_nonneg μ)]
    calc
      (((Real.sqrt (ev μ) : ℝ) : ℂ) * U_C (finProdFinEquiv (x₁, y₁)) μ) *
          (((Real.sqrt (ev μ) : ℝ) : ℂ) * (starRingEnd ℂ) (U_C (finProdFinEquiv (x₂, y₂)) μ))
          = (((Real.sqrt (ev μ) : ℝ) : ℂ) * ((Real.sqrt (ev μ) : ℝ) : ℂ)) *
              U_C (finProdFinEquiv (x₁, y₁)) μ *
              (starRingEnd ℂ) (U_C (finProdFinEquiv (x₂, y₂)) μ) := by ring
      _ = U_C (finProdFinEquiv (x₁, y₁)) μ * ((ev μ : ℝ) : ℂ) *
            (starRingEnd ℂ) (U_C (finProdFinEquiv (x₂, y₂)) μ) := by rw [hsq]; ring
  let V : Matrix (Fin (d₂ * (d₁ * d₂))) (Fin d₁) ℂ :=
    Matrix.of fun p x => K_choi (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1 x
  refine ⟨V, ?_, ?_⟩
  · ext x₂ x₁
    simp only [V, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have h1 : ∀ y : Fin d₂,
        (∑ μ : Fin (d₁ * d₂), star (K_choi μ y x₂) * K_choi μ y x₁) =
        ∑ γ : Fin Ψ.r, star (Ψ.K γ y x₂) * Ψ.K γ y x₁ := by
      intro y
      have hcomm : (∑ μ : Fin (d₁ * d₂), star (K_choi μ y x₂) * K_choi μ y x₁) =
          ∑ μ : Fin (d₁ * d₂), K_choi μ y x₁ * star (K_choi μ y x₂) :=
        Finset.sum_congr rfl fun μ _ => mul_comm _ _
      rw [hcomm, hK_choi_sum x₁ x₂ y y]
      dsimp only [C]
      rw [choiMatrix_apply]
      exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have htp := congrFun (congrFun Ψ.trace_preserving x₂) x₁
    simpa only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply] using htp
  · intro ρ
    ext y₁ y₂
    simp only [partialTraceRight, V, Matrix.of_apply, Matrix.mul_apply,
      conjTranspose_apply, Equiv.symm_apply_apply]
    have hswap1 :
        (∑ μ : Fin (d₁ * d₂), ∑ x₂ : Fin d₁,
          (∑ x₁ : Fin d₁, K_choi μ y₁ x₁ * ρ x₁ x₂) * star (K_choi μ y₂ x₂)) =
        ∑ x₂ : Fin d₁, ∑ x₁ : Fin d₁,
          ρ x₁ x₂ * (∑ μ : Fin (d₁ * d₂), K_choi μ y₁ x₁ * star (K_choi μ y₂ x₂)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by ring
    rw [hswap1]
    simp_rw [hK_choi_sum]
    dsimp only [C]
    simp_rw [choiMatrix_apply]
    unfold CPTPMap.apply
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hswap2 :
        (∑ x₂ : Fin d₁, ∑ x₁ : Fin d₁, ∑ γ : Fin Ψ.r,
          ρ x₁ x₂ * (Ψ.K γ y₁ x₁ * star (Ψ.K γ y₂ x₂))) =
        ∑ γ : Fin Ψ.r, ∑ x₂ : Fin d₁, ∑ x₁ : Fin d₁,
          Ψ.K γ y₁ x₁ * ρ x₁ x₂ * star (Ψ.K γ y₂ x₂) := by
      have hinner : ∀ x₂ : Fin d₁,
          (∑ x₁ : Fin d₁, ∑ γ : Fin Ψ.r, ρ x₁ x₂ * (Ψ.K γ y₁ x₁ * star (Ψ.K γ y₂ x₂))) =
          ∑ γ : Fin Ψ.r, ∑ x₁ : Fin d₁, Ψ.K γ y₁ x₁ * ρ x₁ x₂ * star (Ψ.K γ y₂ x₂) := by
        intro x₂
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun x₁ _ => by ring
      simp_rw [hinner]
      exact Finset.sum_comm
    exact hswap2

/-- Explicit coordinate permutation equivalence `Fin (d * (m + 1)) ≃ Fin (repeatDim d m)`
    intertwining `A ⊗ₘ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)` with `repeatMat m A`. -/
def equivTensorOneRepeat (d : ℕ) : ∀ m : ℕ, Fin (d * (m + 1)) ≃ Fin (repeatDim d m)
  | 0 =>
    { toFun := fun p => (finProdFinEquiv.symm p).1
      invFun := fun a => finProdFinEquiv (a, (0 : Fin 1))
      left_inv := fun p => by
        have hb0 : (finProdFinEquiv.symm p).2 = (0 : Fin 1) :=
          Fin.ext (Nat.lt_one_iff.mp (finProdFinEquiv.symm p).2.2)
        calc
          finProdFinEquiv ((finProdFinEquiv.symm p).1, (0 : Fin 1))
              = finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2) := by
                rw [← hb0]
          _ = p := finProdFinEquiv.apply_symm_apply p
      right_inv := fun a => by
        change (finProdFinEquiv.symm (finProdFinEquiv (a, (0 : Fin 1)))).1 = a
        rw [Equiv.symm_apply_apply] }
  | m + 1 =>
    let stepProd : Fin d × Fin (m + 2) ≃ Fin d ⊕ (Fin d × Fin (m + 1)) :=
      { toFun := fun ⟨a, b⟩ =>
          Fin.cases (Sum.inl a) (fun b' => Sum.inr (a, b')) b
        invFun := fun s =>
          match s with
          | Sum.inl a => (a, 0)
          | Sum.inr ⟨a, b'⟩ => (a, b'.succ)
        left_inv := fun ⟨a, b⟩ => by
          refine Fin.cases ?_ ?_ b
          · simp
          · intro b'; simp
        right_inv := fun s => by
          rcases s with a | ⟨a, b'⟩ <;> simp }
    finProdFinEquiv.symm.trans
      (stepProd.trans
        ((Equiv.sumCongr (Equiv.refl (Fin d))
          (finProdFinEquiv.trans (equivTensorOneRepeat d m))).trans
          finSumFinEquiv))

private lemma equivTensorOneRepeat_symm_inl (d m : ℕ) (a : Fin d) :
    (equivTensorOneRepeat d (m + 1)).symm (finSumFinEquiv (Sum.inl a)) =
      finProdFinEquiv (a, (0 : Fin (m + 2))) := by
  apply (equivTensorOneRepeat d (m + 1)).injective
  refine ((equivTensorOneRepeat d (m + 1)).apply_symm_apply _).trans ?_
  symm
  dsimp only [equivTensorOneRepeat, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

private lemma equivTensorOneRepeat_apply_succ (d m : ℕ) (a : Fin d) (b : Fin (m + 1)) :
    equivTensorOneRepeat d (m + 1) (finProdFinEquiv (a, b.succ)) =
      (finSumFinEquiv (Sum.inr (equivTensorOneRepeat d m (finProdFinEquiv (a, b)))) :
        Fin (repeatDim d (m + 1))) := by
  change (finSumFinEquiv ((Equiv.sumCongr (Equiv.refl (Fin d))
      (finProdFinEquiv.trans (equivTensorOneRepeat d m)))
      (Fin.cases (Sum.inl (finProdFinEquiv.symm (finProdFinEquiv (a, b.succ))).1)
        (fun b' => Sum.inr ((finProdFinEquiv.symm (finProdFinEquiv (a, b.succ))).1, b'))
        (finProdFinEquiv.symm (finProdFinEquiv (a, b.succ))).2)) :
      Fin (repeatDim d (m + 1))) =
    (finSumFinEquiv (Sum.inr (equivTensorOneRepeat d m (finProdFinEquiv (a, b)))) :
      Fin (repeatDim d (m + 1)))
  rw [finProdFinEquiv.symm_apply_apply (a, b.succ)]
  rfl

private lemma equivTensorOneRepeat_symm_inr (d m : ℕ) (r : Fin (repeatDim d m)) :
    (equivTensorOneRepeat d (m + 1)).symm (finSumFinEquiv (Sum.inr r)) =
      finProdFinEquiv ((finProdFinEquiv.symm ((equivTensorOneRepeat d m).symm r)).1,
        (finProdFinEquiv.symm ((equivTensorOneRepeat d m).symm r)).2.succ) := by
  apply (equivTensorOneRepeat d (m + 1)).injective
  refine ((equivTensorOneRepeat d (m + 1)).apply_symm_apply _).trans ?_
  symm
  rw [equivTensorOneRepeat_apply_succ]
  have hp : finProdFinEquiv
      ((finProdFinEquiv.symm ((equivTensorOneRepeat d m).symm r)).1,
       (finProdFinEquiv.symm ((equivTensorOneRepeat d m).symm r)).2) =
      (equivTensorOneRepeat d m).symm r :=
    finProdFinEquiv.apply_symm_apply _
  rw [hp, (equivTensorOneRepeat d m).apply_symm_apply]

/-- Permutation matrix `W_{p, q} = δ_{e p, q}` associated to any equivalence `e : Fin n₁ ≃ Fin n₂`. -/
def permIsoMatrix {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) : Matrix (Fin n₁) (Fin n₂) ℂ :=
  Matrix.of fun p q => if e p = q then 1 else 0

lemma permIsoMatrix_mul_conj {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    permIsoMatrix e * (permIsoMatrix e)ᴴ = 1 := by
  ext p₁ p₂
  simp only [permIsoMatrix, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e p₁)]
  · simp only [↓reduceIte, one_mul]
    by_cases hp : p₁ = p₂
    · subst hp; simp
    · have hne : e p₂ ≠ e p₁ := fun h => hp (e.injective h.symm)
      simp [hp, hne, Matrix.one_apply_ne]
  · intro q _ hne; simp [Ne.symm hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma permIsoMatrix_conj_mul {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    (permIsoMatrix e)ᴴ * permIsoMatrix e = 1 := by
  ext q₁ q₂
  simp only [permIsoMatrix, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm q₁)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul]
    by_cases hq : q₁ = q₂
    · subst hq; simp
    · simp [hq, Matrix.one_apply_ne]
  · intro p _ hne
    have hne' : e p ≠ q₁ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
    simp [hne']
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma permIsoMatrix_conj_apply {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (M : Matrix (Fin n₁) (Fin n₁) ℂ) (q₁ q₂ : Fin n₂) :
    ((permIsoMatrix e)ᴴ * M * permIsoMatrix e) q₁ q₂ = M (e.symm q₁) (e.symm q₂) := by
  simp only [permIsoMatrix, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm q₂)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (e.symm q₁)]
    · simp
    · intro p _ hne
      have hne' : e p ≠ q₁ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      simp [hne']
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro p _ hne
    have hne' : e p ≠ q₂ := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
    simp [hne']
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

lemma permIsoMatrix_tensor_one_eq_repeatMat (d : ℕ) :
    ∀ (m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ),
      (permIsoMatrix (equivTensorOneRepeat d m))ᴴ *
        (A ⊗ₘ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) *
        permIsoMatrix (equivTensorOneRepeat d m) =
      repeatMat m A
  | 0, A => by
    change (permIsoMatrix (equivTensorOneRepeat d 0))ᴴ *
        (A ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        permIsoMatrix (equivTensorOneRepeat d 0) = A
    ext a₁ a₂
    rw [permIsoMatrix_conj_apply]
    change (A ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (finProdFinEquiv (a₁, (0 : Fin 1))) (finProdFinEquiv (a₂, (0 : Fin 1))) = A a₁ a₂
    rw [matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.one_apply_eq, mul_one]
  | m + 1, A => by
    ext q₁ q₂
    rw [permIsoMatrix_conj_apply]
    rw [← finSumFinEquiv.apply_symm_apply q₁, ← finSumFinEquiv.apply_symm_apply q₂]
    rcases finSumFinEquiv.symm q₁ with a₁ | r₁ <;>
      rcases finSumFinEquiv.symm q₂ with a₂ | r₂
    · rw [equivTensorOneRepeat_symm_inl, equivTensorOneRepeat_symm_inl]
      change (A ⊗ₘ (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ))
          (finProdFinEquiv (a₁, 0)) (finProdFinEquiv (a₂, 0)) =
        (A ⊕ₘ repeatMat m A) (finSumFinEquiv (Sum.inl a₁)) (finSumFinEquiv (Sum.inl a₂))
      rw [matDirectSum_apply_inl_inl, matTensor_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.one_apply_eq, mul_one]
    · rw [equivTensorOneRepeat_symm_inl, equivTensorOneRepeat_symm_inr]
      let p₂ := (equivTensorOneRepeat d m).symm r₂
      change (A ⊗ₘ (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ))
          (finProdFinEquiv (a₁, 0))
          (finProdFinEquiv ((finProdFinEquiv.symm p₂).1, (finProdFinEquiv.symm p₂).2.succ)) =
        (A ⊕ₘ repeatMat m A) (finSumFinEquiv (Sum.inl a₁)) (finSumFinEquiv (Sum.inr r₂))
      rw [matDirectSum_apply_inl_inr, matTensor_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.one_apply_ne (Fin.succ_ne_zero _).symm, mul_zero]
    · rw [equivTensorOneRepeat_symm_inr, equivTensorOneRepeat_symm_inl]
      let p₁ := (equivTensorOneRepeat d m).symm r₁
      change (A ⊗ₘ (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ))
          (finProdFinEquiv ((finProdFinEquiv.symm p₁).1, (finProdFinEquiv.symm p₁).2.succ))
          (finProdFinEquiv (a₂, 0)) =
        (A ⊕ₘ repeatMat m A) (finSumFinEquiv (Sum.inr r₁)) (finSumFinEquiv (Sum.inl a₂))
      rw [matDirectSum_apply_inr_inl, matTensor_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.one_apply_ne (Fin.succ_ne_zero _), mul_zero]
    · rw [equivTensorOneRepeat_symm_inr, equivTensorOneRepeat_symm_inr]
      let p₁ := (equivTensorOneRepeat d m).symm r₁
      let p₂ := (equivTensorOneRepeat d m).symm r₂
      change (A ⊗ₘ (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ))
          (finProdFinEquiv ((finProdFinEquiv.symm p₁).1, (finProdFinEquiv.symm p₁).2.succ))
          (finProdFinEquiv ((finProdFinEquiv.symm p₂).1, (finProdFinEquiv.symm p₂).2.succ)) =
        (A ⊕ₘ repeatMat m A) (finSumFinEquiv (Sum.inr r₁)) (finSumFinEquiv (Sum.inr r₂))
      rw [matDirectSum_apply_inr_inr, ← permIsoMatrix_tensor_one_eq_repeatMat d m A,
          permIsoMatrix_conj_apply, matTensor_apply, matTensor_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [Matrix.one_apply, Fin.succ_inj]
      rfl

/-! ## 3. Positive-Definite Experiment Functionals and Theorem F -/

/-- A positive-definite quantum statistical experiment: every row `X i` (`i ∈ Fin h`) is strictly
    positive definite (`IsPD (X i)`, without requiring unit trace). -/
def IsPDExperiment {h d : ℕ} (X : Experiment h d) : Prop :=
  ∀ i : Fin h, IsPD (X i)

/-- Axiomatic specification of a nonnegative (including strictly positive) experiment functional
    `F` on positive-definite `h`-hypothesis experiments (`0 < d`), with normalized nonnegative
    scalar homogeneity weights `w : Fin h → ℝ` (`w i ≥ 0`, `∑ i, w i = 1`). -/
structure ExperimentFunctional (h : ℕ) (w : Fin h → ℝ) where
  hw_nonneg : ∀ i : Fin h, 0 ≤ w i
  hw_sum : ∑ i : Fin h, w i = 1
  eval : ∀ {d : ℕ}, 0 < d → Experiment h d → ℝ
  eval_nonneg : ∀ {d : ℕ} (hd : 0 < d) {X : Experiment h d},
    IsPDExperiment X → 0 ≤ eval hd X
  unitary_invariant : ∀ {d : ℕ} (hd : 0 < d) {X : Experiment h d},
    IsPDExperiment X →
    ∀ {U : Matrix (Fin d) (Fin d) ℂ}, U * Uᴴ = 1 → Uᴴ * U = 1 →
      eval hd (fun i => U * X i * Uᴴ) = eval hd X
  directSum_add : ∀ {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {X₁ : Experiment h d₁} {X₂ : Experiment h d₂},
    IsPDExperiment X₁ → IsPDExperiment X₂ →
      eval (Nat.add_pos_left hd₁ d₂) (fun i => X₁ i ⊕ₘ X₂ i) =
        eval hd₁ X₁ + eval hd₂ X₂
  tensor_mul : ∀ {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {X₁ : Experiment h d₁} {X₂ : Experiment h d₂},
    IsPDExperiment X₁ → IsPDExperiment X₂ →
      eval (Nat.mul_pos hd₁ hd₂) (X₁ ⊗ₑ X₂) =
        eval hd₁ X₁ * eval hd₂ X₂
  homog_pos : ∀ {d : ℕ} (hd : 0 < d) {X : Experiment h d},
    IsPDExperiment X →
    ∀ {c : Fin h → ℝ}, (∀ i : Fin h, 0 < c i) →
      eval hd (fun i => ((c i : ℝ) : ℂ) • X i) =
        (∏ i : Fin h, (c i) ^ (w i)) * eval hd X

/-- Slotwise Loewner monotonicity of `F` on positive definite experiments across all `0 < d`. -/
def IsSlotwiseLoewnerMonotone {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) : Prop :=
  ∀ {d : ℕ} (hd : 0 < d) {X X' : Experiment h d},
    IsPDExperiment X → IsPDExperiment X' →
    (∀ i : Fin h, X i ≼ₗ X' i) →
      F.eval hd X ≤ F.eval hd X'

/-- Global common `CPTPMap` data-processing monotonicity of `F` on positive definite experiments:
    for every `Φ : CPTPMap d₁ d₂` (`0 < d₁, d₂`) mapping `X` to a positive definite experiment
    `Φ(X)`, `F(X) ≤ F(Φ(X))`. -/
def IsCPTPDataProcessingMonotone {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) : Prop :=
  ∀ {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {X : Experiment h d₁},
    IsPDExperiment X →
    ∀ (Φ : CPTPMap d₁ d₂), IsPDExperiment (fun i => Φ.apply (X i)) →
      F.eval hd₁ X ≤ F.eval hd₂ (fun i => Φ.apply (X i))

lemma ExperimentFunctional.h_pos {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) : 0 < h := by
  by_contra hh0
  have hz : h = 0 := Nat.eq_zero_of_not_pos hh0
  subst hz
  have hsum := F.hw_sum
  simp at hsum

/-- Uniform positive scalar homogeneity of `F`: `F(c • X) = c * F(X)` for `c > 0`, since
    `∏ i, c ^ (w i) = c ^ (∑ i, w i) = c ^ 1 = c`! -/
lemma ExperimentFunctional.homog_uniform_pos {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) {d : ℕ} (hd : 0 < d)
    {X : Experiment h d} (hX : IsPDExperiment X) {c : ℝ} (hc : 0 < c) :
    F.eval hd (fun i => ((c : ℝ) : ℂ) • X i) = c * F.eval hd X := by
  rw [F.homog_pos hd hX (fun _ => hc)]
  have hprod : ∀ s : Finset (Fin h),
      (∏ i ∈ s, c ^ (w i)) = c ^ (∑ i ∈ s, w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, ← Real.rpow_add hc, Finset.sum_insert ha]
  rw [hprod Finset.univ, F.hw_sum, Real.rpow_one]

/-- Equal-dimension isometric invariance of `F`: if `d₂ = d₁` and `W : Matrix (Fin d₁) (Fin d₂) ℂ`
    satisfies `W * Wᴴ = 1` and `Wᴴ * W = 1`, then `F(Wᴴ · W) = F(·)`. -/
lemma ExperimentFunctional.iso_invariant {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) {d₁ d₂ : ℕ} (hdim : d₂ = d₁)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {X : Experiment h d₁} (hX : IsPDExperiment X)
    {W : Matrix (Fin d₁) (Fin d₂) ℂ} (hWW : W * Wᴴ = 1) (hWhW : Wᴴ * W = 1) :
    F.eval hd₂ (fun i => Wᴴ * X i * W) = F.eval hd₁ X := by
  subst hdim
  have hp : hd₂ = hd₁ := Subsingleton.elim _ _
  rw [hp]
  have h1 : Wᴴ * (Wᴴ)ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWhW
  have h2 : (Wᴴ)ᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWW
  have hinv := F.unitary_invariant hd₁ hX h1 h2
  simpa only [conjTranspose_conjTranspose] using hinv

lemma ExperimentFunctional.eval_repeatMat {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) {d : ℕ} (hd : 0 < d)
    {X : Experiment h d} (hX : IsPDExperiment X) :
    ∀ m : ℕ, F.eval (repeatDim_pos hd m) (fun i => repeatMat m (X i)) =
      ((m + 1 : ℕ) : ℝ) * F.eval hd X
  | 0 => by
    change F.eval hd X = ((0 + 1 : ℕ) : ℝ) * F.eval hd X
    simp
  | m + 1 => by
    have hrep_pd : IsPDExperiment (fun i => repeatMat m (X i)) := by
      intro i
      induction m with
      | zero => exact hX i
      | succ m' ih => exact isPD_matDirectSum (hX i) ih
    change F.eval (Nat.add_pos_left hd (repeatDim d m))
        (fun i => X i ⊕ₘ repeatMat m (X i)) = _
    rw [F.directSum_add hd (repeatDim_pos hd m) hX hrep_pd,
        F.eval_repeatMat hd hX m]
    push_cast; ring

/-- Tensoring with the `r × r` identity (`r > 0`) scales `F` by `r`:
    `F(fun i => Y i ⊗ₘ 1_r) = (r : ℝ) * F(Y)`. -/
lemma ExperimentFunctional.eval_tensor_one {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) {d r : ℕ} (hd : 0 < d) (hr : 0 < r)
    {Y : Experiment h d} (hY : IsPDExperiment Y) :
    F.eval (Nat.mul_pos hd hr) (fun i => Y i ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ)) =
      (r : ℝ) * F.eval hd Y := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr) with ⟨m, rfl⟩
  let e := equivTensorOneRepeat d m
  let W := permIsoMatrix e
  have hdim : repeatDim d m = d * (m + 1) :=
    (repeatDim_eq_mul d m).trans (Nat.mul_comm (m + 1) d)
  have hYn_pd : IsPDExperiment (fun i => Y i ⊗ₘ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :=
    fun i => (hY i).matTensor (isPD_one (m + 1))
  have hiso := F.iso_invariant hdim (Nat.mul_pos hd hr) (repeatDim_pos hd m) hYn_pd
    (permIsoMatrix_mul_conj e) (permIsoMatrix_conj_mul e)
  have hfun : (fun i => Wᴴ * (Y i ⊗ₘ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) * W) =
      fun i => repeatMat m (Y i) := by
    funext i
    exact permIsoMatrix_tensor_one_eq_repeatMat d m (Y i)
  rw [← hiso, hfun, F.eval_repeatMat hd hY m]

/-- Multiplicity folding invariance of `F` across any `BlockTree`:
    `F(evalCompWeighted f) = F(evalFull f)` WITHOUT any data-processing assumption! -/
lemma BlockTree.experimentFunctional_evalCompWeighted_eq_evalFull
    {h : ℕ} {w : Fin h → ℝ} (F : ExperimentFunctional h w) :
    ∀ (T : BlockTree)
      (f : Fin h → ∀ ℓ : T.LeafIdx, Matrix (Fin (T.leafDim ℓ)) (Fin (T.leafDim ℓ)) ℂ),
      (∀ (i : Fin h) (ℓ : T.LeafIdx), IsPD (f i ℓ)) →
      F.eval T.compDim_pos (fun i => T.evalCompWeighted (f i)) =
        F.eval T.fullDim_pos (fun i => T.evalFull (f i))
  | .leaf d₀ m_mult hd₀, f, hf => by
    let k : ℝ := (m_mult + 1 : ℕ)
    have hk_pos : 0 < k := by dsimp only [k]; positivity
    let X₀ : Experiment h d₀ := fun i => f i ()
    have hX₀ : IsPDExperiment X₀ := fun i => hf i ()
    change F.eval hd₀ (fun i => ((k : ℝ) : ℂ) • X₀ i) =
      F.eval (repeatDim_pos hd₀ m_mult) (fun i => repeatMat m_mult (X₀ i))
    rw [F.homog_uniform_pos hd₀ hX₀ hk_pos, F.eval_repeatMat hd₀ hX₀ m_mult]
  | .node L R, f, hf => by
    change F.eval (Nat.add_pos_left L.compDim_pos R.compDim)
        (fun i => L.evalCompWeighted (fun a => f i (Sum.inl a)) ⊕ₘ
          R.evalCompWeighted (fun b => f i (Sum.inr b))) =
      F.eval (Nat.add_pos_left L.fullDim_pos R.fullDim)
        (fun i => L.evalFull (fun a => f i (Sum.inl a)) ⊕ₘ
          R.evalFull (fun b => f i (Sum.inr b)))
    rw [F.directSum_add L.compDim_pos R.compDim_pos
          (fun i => L.isPD_evalCompWeighted _ fun a => hf i (Sum.inl a))
          (fun i => R.isPD_evalCompWeighted _ fun b => hf i (Sum.inr b)),
        F.directSum_add L.fullDim_pos R.fullDim_pos
          (fun i => L.isPD_evalFull _ fun a => hf i (Sum.inl a))
          (fun i => R.isPD_evalFull _ fun b => hf i (Sum.inr b)),
        L.experimentFunctional_evalCompWeighted_eq_evalFull F
          (fun i a => f i (Sum.inl a)) (fun i a => hf i (Sum.inl a)),
        R.experimentFunctional_evalCompWeighted_eq_evalFull F
          (fun i b => f i (Sum.inr b)) (fun i b => hf i (Sum.inr b))]

/-- For every `N = k + 1 ≥ 1`, `F(expTensorPow X N) = (F(X)) ^ N` (starting from `N = 1` via
    `1 * d = d` permutation invariance, avoiding any `N = 0` convention!). -/
lemma ExperimentFunctional.eval_expTensorPow_pos {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) {d : ℕ} (hd : 0 < d)
    {X : Experiment h d} (hX : IsPDExperiment X) :
    ∀ k : ℕ, F.eval (pow_pos hd (k + 1)) (expTensorPow X (k + 1)) =
      (F.eval hd X) ^ (k + 1)
  | 0 => by
    let e : Fin (1 * d) ≃ Fin d := finCongr (Nat.one_mul d)
    let W : Matrix (Fin (1 * d)) (Fin d) ℂ := permIsoMatrix e
    have hX1_pd : IsPDExperiment (fun i => (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ X i) :=
      fun i => (isPD_one 1).matTensor (hX i)
    have hconj1 : ∀ A : Matrix (Fin d) (Fin d) ℂ,
        Wᴴ * ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ A) * W = A := by
      intro A
      ext i₁ i₂
      rw [permIsoMatrix_conj_apply, matTensor_apply]
      have hfst : ∀ i : Fin d, (finProdFinEquiv.symm (e.symm i)).1 = (0 : Fin 1) :=
        fun _ => Subsingleton.elim _ _
      have hsnd : ∀ i : Fin d, (finProdFinEquiv.symm (e.symm i)).2 = i := by
        intro i
        have hpair : finProdFinEquiv ((0 : Fin 1), i) = e.symm i := by
          apply Fin.ext; simp [e]
        rw [← hpair, Equiv.symm_apply_apply]
      rw [hfst i₁, hfst i₂, hsnd i₁, hsnd i₂, Matrix.one_apply_eq, one_mul]
    have hdim : d = 1 * d := (Nat.one_mul d).symm
    have hiso := F.iso_invariant hdim (pow_pos hd 1) hd hX1_pd
      (permIsoMatrix_mul_conj e) (permIsoMatrix_conj_mul e)
    have hfun : (fun i => Wᴴ * ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ X i) * W) = X := by
      funext i; exact hconj1 (X i)
    rw [hfun] at hiso
    rw [pow_one (F.eval hd X)]
    exact hiso.symm
  | k + 1 => by
    have hXk_pd : IsPDExperiment (expTensorPow X (k + 1)) := by
      intro i
      have haux : ∀ n : ℕ, IsPD (matTensorPow (X i) n) := by
        intro n
        induction n with
        | zero => exact isPD_one 1
        | succ n ih => exact ih.matTensor (hX i)
      exact haux (k + 1)
    change F.eval (Nat.mul_pos (pow_pos hd (k + 1)) hd)
        (expTensorPow X (k + 1) ⊗ₑ X) = _
    rw [F.tensor_mul (pow_pos hd (k + 1)) hd hXk_pd hX,
        F.eval_expTensorPow_pos hd hX k]
    ring

/-! ### Forward Direction: Global `CPTPMap` Monotonicity `⟹` Slotwise Loewner Monotonicity -/

/-- Left direct-sum block projection `[I_d | 0] : Matrix (Fin d) (Fin (d + d)) ℂ`. -/
def leftProjBlock (d : ℕ) : Matrix (Fin d) (Fin (d + d)) ℂ :=
  Matrix.of fun i p =>
    match finSumFinEquiv.symm p with
    | Sum.inl i' => if i = i' then 1 else 0
    | Sum.inr _ => 0

/-- Right direct-sum block projection `[0 | I_d] : Matrix (Fin d) (Fin (d + d)) ℂ`. -/
def rightProjBlock (d : ℕ) : Matrix (Fin d) (Fin (d + d)) ℂ :=
  Matrix.of fun i p =>
    match finSumFinEquiv.symm p with
    | Sum.inl _ => 0
    | Sum.inr i' => if i = i' then 1 else 0

private lemma leftProjBlock_inl (d : ℕ) (i x : Fin d) :
    leftProjBlock d i (finSumFinEquiv (Sum.inl x)) = if i = x then 1 else 0 := by
  dsimp only [leftProjBlock]
  rw [Matrix.of_apply, Equiv.symm_apply_apply]

private lemma leftProjBlock_inr (d : ℕ) (i y : Fin d) :
    leftProjBlock d i (finSumFinEquiv (Sum.inr y)) = 0 := by
  dsimp only [leftProjBlock]
  rw [Matrix.of_apply, Equiv.symm_apply_apply]

private lemma rightProjBlock_inl (d : ℕ) (i x : Fin d) :
    rightProjBlock d i (finSumFinEquiv (Sum.inl x)) = 0 := by
  dsimp only [rightProjBlock]
  rw [Matrix.of_apply, Equiv.symm_apply_apply]

private lemma rightProjBlock_inr (d : ℕ) (i y : Fin d) :
    rightProjBlock d i (finSumFinEquiv (Sum.inr y)) = if i = y then 1 else 0 := by
  dsimp only [rightProjBlock]
  rw [Matrix.of_apply, Equiv.symm_apply_apply]

/-- Block-label-forgetting channel `Γ(A ⊕ₘ B) = A + B` (`CPTPMap (d + d) d`) with two Kraus slices
    `K_0 = [I_d | 0]` and `K_1 = [0 | I_d]`. -/
def forgetDirectSumCPTP (d : ℕ) : CPTPMap (d + d) d where
  r := 2
  K := Fin.cases (leftProjBlock d) (fun _ => rightProjBlock d)
  trace_preserving := by
    rw [Fin.sum_univ_two]
    dsimp only [Fin.cases_zero]
    have h1 : (Fin.cases (leftProjBlock d) (fun _ => rightProjBlock d) (1 : Fin 2)) =
        rightProjBlock d := rfl
    rw [h1]
    ext p q
    rw [← finSumFinEquiv.apply_symm_apply p, ← finSumFinEquiv.apply_symm_apply q]
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply]
    rcases finSumFinEquiv.symm p with i₁ | j₁ <;>
      rcases finSumFinEquiv.symm q with i₂ | j₂
    · simp_rw [leftProjBlock_inl, rightProjBlock_inl, star_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte, star_one, one_mul]
        by_cases h : i₁ = i₂
        · subst h; simp only [↓reduceIte, Matrix.one_apply_eq]
        · simp only [h, ↓reduceIte]
          rw [Matrix.one_apply_ne (finSumFinEquiv.injective.ne (Sum.inl_injective.ne h))]
      · intro i _ hne
        simp only [hne, ↓reduceIte, star_zero, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
    · simp_rw [leftProjBlock_inr, rightProjBlock_inl, star_zero, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hne : finSumFinEquiv (m := d) (n := d) (Sum.inl i₁) ≠
          finSumFinEquiv (Sum.inr j₂) :=
        fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
      rw [Matrix.one_apply_ne hne]
    · simp_rw [leftProjBlock_inr, rightProjBlock_inl, star_zero, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero]
      have hne : finSumFinEquiv (m := d) (n := d) (Sum.inr j₁) ≠
          finSumFinEquiv (Sum.inl i₂) :=
        fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
      rw [Matrix.one_apply_ne hne]
    · simp_rw [leftProjBlock_inr, rightProjBlock_inr, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j₁]
      · simp only [↓reduceIte, star_one, one_mul]
        by_cases h : j₁ = j₂
        · subst h; simp only [↓reduceIte, Matrix.one_apply_eq]
        · simp only [h, ↓reduceIte]
          rw [Matrix.one_apply_ne (finSumFinEquiv.injective.ne (Sum.inr_injective.ne h))]
      · intro j _ hne
        simp only [hne, ↓reduceIte, star_zero, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j₁))

lemma forgetDirectSumCPTP_apply {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℂ) :
    (forgetDirectSumCPTP d).apply (A ⊕ₘ B) = A + B := by
  unfold CPTPMap.apply forgetDirectSumCPTP
  rw [Fin.sum_univ_two]
  change leftProjBlock d * (A ⊕ₘ B) * (leftProjBlock d)ᴴ +
      rightProjBlock d * (A ⊕ₘ B) * (rightProjBlock d)ᴴ = A + B
  ext i₁ i₂
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply]
  congr 1
  · rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp_rw [leftProjBlock_inl, leftProjBlock_inr, star_zero, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i₂]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp_rw [leftProjBlock_inl, leftProjBlock_inr, zero_mul,
        Finset.sum_const_zero, add_zero, matDirectSum_apply_inl_inl]
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte, one_mul]
      · intro x _ hne; simp only [Ne.symm hne, ↓reduceIte, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
    · intro x _ hne; simp only [Ne.symm hne, ↓reduceIte, star_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₂))
  · rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp_rw [rightProjBlock_inl, rightProjBlock_inr, star_zero, mul_zero,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i₂]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp_rw [rightProjBlock_inl, rightProjBlock_inr, zero_mul,
        Finset.sum_const_zero, zero_add, matDirectSum_apply_inr_inr]
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte, one_mul]
      · intro y _ hne; simp only [Ne.symm hne, ↓reduceIte, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
    · intro y _ hne; simp only [Ne.symm hne, ↓reduceIte, star_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₂))

/-- **Theorem F (Forward Direction: Global `CPTPMap` Monotonicity `⟹` Slotwise Loewner Monotonicity)**:
    Given `0 ≺ X_i ≼ₗ X'_i`, pad with the strictly positive definite slack block
    `R_i = (X'_i - X_i) + ε • X'_i ≻ 0`, apply `forgetDirectSumCPTP d` to obtain `(1 + ε) • X'_i`,
    and let `ε ↓ 0` by positive scalar homogeneity! -/
theorem slotwise_loewner_mono_of_cptp_data_processing {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) (hdpi : IsCPTPDataProcessingMonotone F) :
    IsSlotwiseLoewnerMonotone F := by
  intro d hd X X' hX hX' hle
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep_k : ∀ k : ℕ, F.eval hd X ≤ (1 + ε k) * F.eval hd X' := by
    intro k
    let R : Experiment h d := fun i => (X' i - X i) + ((ε k : ℝ) : ℂ) • X' i
    have hR_pd : IsPDExperiment R := by
      intro i
      refine ⟨(hle i).1.add (((hX' i).isPSD.smul_real (le_of_lt (hε_pos k))).1), fun v hv => ?_⟩
      dsimp only [R]
      rw [vecQuad_add, Complex.add_re, vecQuad_smul_real]
      exact add_pos_of_nonneg_of_pos ((hle i).2 v) (mul_pos (hε_pos k) ((hX' i).2 v hv))
    have hXR_pd : IsPDExperiment (fun i => X i ⊕ₘ R i) :=
      fun i => isPD_matDirectSum (hX i) (hR_pd i)
    have hforget_eq : (fun i => (forgetDirectSumCPTP d).apply (X i ⊕ₘ R i)) =
        fun i => (((1 + ε k : ℝ)) : ℂ) • X' i := by
      funext i
      rw [forgetDirectSumCPTP_apply]
      dsimp only [R]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have h1ε_pos : 0 < 1 + ε k := by linarith [hε_pos k]
    have hscale_pd : IsPDExperiment (fun i => (((1 + ε k : ℝ)) : ℂ) • X' i) := by
      intro i
      refine ⟨((hX' i).isPSD.smul_real (le_of_lt h1ε_pos)).1, fun v hv => ?_⟩
      rw [vecQuad_smul_real]
      exact mul_pos h1ε_pos ((hX' i).2 v hv)
    have hout_pd : IsPDExperiment (fun i => (forgetDirectSumCPTP d).apply (X i ⊕ₘ R i)) := by
      rwa [hforget_eq]
    calc
      F.eval hd X ≤ F.eval hd X + F.eval hd R :=
        le_add_of_nonneg_right (F.eval_nonneg hd hR_pd)
      _ = F.eval (Nat.add_pos_left hd d) (fun i => X i ⊕ₘ R i) :=
        (F.directSum_add hd hd hX hR_pd).symm
      _ ≤ F.eval hd (fun i => (forgetDirectSumCPTP d).apply (X i ⊕ₘ R i)) :=
        hdpi (Nat.add_pos_left hd d) hd hXR_pd (forgetDirectSumCPTP d) hout_pd
      _ = (1 + ε k) * F.eval hd X' := by
        rw [hforget_eq, F.homog_uniform_pos hd hX' h1ε_pos]
  have ht_lim : Tendsto (fun k : ℕ => (1 + ε k) * F.eval hd X') atTop (𝓝 (F.eval hd X')) := by
    have h1 : Tendsto (fun k : ℕ => 1 + ε k) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hε_tendsto
    simpa using h1.mul tendsto_const_nhds
  exact ge_of_tendsto ht_lim (Eventually.of_forall hstep_k)

/-! ### Converse Direction: Slotwise Loewner Monotonicity `⟹` Global `CPTPMap` Monotonicity -/

/-- Every strictly positive definite matrix `Y ∈ M_d(ℂ)` (`0 < d`) admits a uniform positive scalar
    lower bound `μ • 1 ≼ₗ Y` with `0 < μ`. -/
lemma exists_pos_smul_one_loewner_le_of_isPD {d : ℕ} (hd : 0 < d)
    {Y : Matrix (Fin d) (Fin d) ℂ} (hY : IsPD Y) :
    ∃ μ : ℝ, 0 < μ ∧ ((μ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≼ₗ Y := by
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ hY.1.eigenvalues huniv_ne with ⟨a₀, _, ha₀_min⟩
  let μ : ℝ := hY.1.eigenvalues a₀
  refine ⟨μ, hY.eigenvalues_pos a₀, ?_⟩
  have hdiff : Y - ((μ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      matCFC hY.1 (fun t => t - μ) := by
    have h1 : Y = matCFC hY.1 (fun t => t) := (matCFC_id hY.1).symm
    have h2 : ((μ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = matCFC hY.1 (fun _ => μ) := by
      rw [← matCFC_const_one hY.1]
      unfold matCFC
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext p q; by_cases hpq : p = q <;> simp [hpq]
    rw [congrArg₂ (· - ·) h1 h2, matCFC_sub]
  rw [LoewnerLE, hdiff]
  exact isPSD_matCFC hY.1 fun a => sub_nonneg.mpr (ha₀_min a (Finset.mem_univ a))

/-- **Single-Shot Polynomial Dimension Bound from Slotwise Loewner Monotonicity**:
    If `F` is slotwise Loewner monotone on positive definite experiments, then for EVERY single-shot
    channel `Ψ : CPTPMap L₁ L₂` (`0 < L₁, L₂`) mapping a positive definite experiment `X` to a
    positive definite experiment `Y = Ψ(X)`,
    `F(X) ≤ (L₁ * L₂ ^ 2 : ℝ) * F(Ψ(X))`! -/
theorem single_shot_dim_bound_of_slotwise_loewner {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) (hmono : IsSlotwiseLoewnerMonotone F)
    {L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {X : Experiment h L₁} (hX : IsPDExperiment X)
    (Ψ : CPTPMap L₁ L₂) (hY : IsPDExperiment (fun i => Ψ.apply (X i))) :
    F.eval hL₁ X ≤ (((L₁ * L₂ ^ 2 : ℕ) : ℝ)) * F.eval hL₂ (fun i => Ψ.apply (X i)) := by
  let r : ℕ := L₁ * L₂
  have hr : 0 < r := Nat.mul_pos hL₁ hL₂
  let D : ℕ := L₂ * r
  have hD : 0 < D := Nat.mul_pos hL₂ hr
  let Y : Experiment h L₂ := fun i => Ψ.apply (X i)
  rcases exists_choi_stinespring_isometry Ψ with ⟨V, hVhV, hV_ptr⟩
  -- Common positive lower bound `μ₀ > 0` such that `∀ i : Fin h, μ₀ • 1_D ≼ₗ Y i ⊗ₘ 1_r`!
  have hh_pos : 0 < h := F.h_pos
  choose μ_i hμi_pos hμi_le using fun i : Fin h =>
    exists_pos_smul_one_loewner_le_of_isPD hL₂ (hY i)
  rcases Finset.exists_min_image Finset.univ μ_i ⟨⟨0, hh_pos⟩, Finset.mem_univ _⟩ with
    ⟨i_min, _, hi_min⟩
  let μ₀ : ℝ := μ_i i_min
  have hμ₀_pos : 0 < μ₀ := hμi_pos i_min
  have hμ₀_dom : ∀ i : Fin h,
      ((μ₀ : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≼ₗ
        (Y i ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ)) := by
    intro i
    have h1 : ((μ₀ : ℝ) : ℂ) • (1 : Matrix (Fin L₂) (Fin L₂) ℂ) ≼ₗ Y i := by
      have hle_μ : μ₀ ≤ μ_i i := hi_min i (Finset.mem_univ i)
      have hstep : ((μ₀ : ℝ) : ℂ) • (1 : Matrix (Fin L₂) (Fin L₂) ℂ) ≼ₗ
          ((μ_i i : ℝ) : ℂ) • (1 : Matrix (Fin L₂) (Fin L₂) ℂ) := by
        have hsub : ((μ_i i : ℝ) : ℂ) • (1 : Matrix (Fin L₂) (Fin L₂) ℂ) -
            ((μ₀ : ℝ) : ℂ) • 1 = (((μ_i i - μ₀ : ℝ)) : ℂ) • 1 := by
          rw [← sub_smul]; push_cast; rfl
        rw [LoewnerLE, hsub]
        exact (isPSD_one L₂).smul_real (sub_nonneg.mpr hle_μ)
      exact hstep.trans (hμi_le i)
    have hten : (Y i - ((μ₀ : ℝ) : ℂ) • 1) ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ) =
        (Y i ⊗ₘ 1) - ((μ₀ : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have hsm : (((μ₀ : ℝ) : ℂ) • (1 : Matrix (Fin L₂) (Fin L₂) ℂ)) ⊗ₘ
          (1 : Matrix (Fin r) (Fin r) ℂ) =
          ((μ₀ : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        dsimp only [D]
        rw [← matTensor_one L₂ r]
        ext p q
        simp only [matTensor_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      rw [← hsm]
      ext p q
      simp only [matTensor_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul]
    rw [LoewnerLE, ← hten]
    exact isPSD_matTensor_one h1
  -- Range projection `P_V = V * Vᴴ` on `ℂ^D` and orthogonal complement `1 - P_V`!
  let P_V : Matrix (Fin D) (Fin D) ℂ := V * Vᴴ
  have hPV_orth : IsOrthProj P_V := by
    refine ⟨?_, ?_⟩
    · dsimp only [P_V]; rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    · dsimp only [P_V]
      calc
        (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hVhV, Matrix.mul_one]
  have hL₂_pos_real : (0 : ℝ) < (L₂ : ℝ) := Nat.cast_pos.mpr hL₂
  have hdim_mul_eq : (((L₁ * L₂ ^ 2 : ℕ) : ℝ)) = (L₂ : ℝ) * (r : ℝ) := by
    dsimp only [r]; push_cast; ring
  by_cases hcomp0 : (1 : Matrix (Fin D) (Fin D) ℂ) - P_V = 0
  · -- Case 1 (`P_V = 1`): `V * Vᴴ = 1` and `Vᴴ * V = 1`, so `L₁ = D` and `V` is already unitary!
    have hVVh : V * Vᴴ = 1 := (sub_eq_zero.mp hcomp0).symm
    have hdim_eq : L₁ = D := by
      have htr1 : Matrix.trace (V * Vᴴ) = (D : ℂ) := by
        rw [hVVh, Matrix.trace_one, Fintype.card_fin]
      have htr2 : Matrix.trace (V * Vᴴ) = (L₁ : ℂ) := by
        rw [Matrix.trace_mul_comm V (Vᴴ), hVhV, Matrix.trace_one, Fintype.card_fin]
      exact Nat.cast_injective (R := ℂ) (htr2.symm.trans htr1)
    have hVXV_pd : IsPDExperiment (fun i => V * X i * Vᴴ) := by
      intro i
      have hVH : (Vᴴ)ᴴ = V := conjTranspose_conjTranspose V
      have hiso_VH : (Vᴴ)ᴴ * Vᴴ = 1 := by rw [hVH]; exact hVVh
      have h := isPD_isometry_conj (V := Vᴴ) (hX i) hiso_VH
      simpa only [hVH] using h
    have hiso_X : F.eval hD (fun i => V * X i * Vᴴ) = F.eval hL₁ X := by
      have h := F.iso_invariant hdim_eq hD hL₁ hVXV_pd hVVh hVhV
      have hrec : (fun i => Vᴴ * (V * X i * Vᴴ) * V) = X := by
        funext i
        calc
          Vᴴ * (V * X i * Vᴴ) * V = (Vᴴ * V) * X i * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = X i := by rw [hVhV, Matrix.one_mul, Matrix.mul_one]
      rw [hrec] at h
      exact h.symm
    have hRHS_pd : IsPDExperiment
        (fun i => ((L₂ : ℝ) : ℂ) • (Y i ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ))) := by
      intro i
      have hten_pd := (hY i).matTensor (isPD_one r)
      refine ⟨(hten_pd.isPSD.smul_real (le_of_lt hL₂_pos_real)).1, fun v hv => ?_⟩
      rw [vecQuad_smul_real]
      exact mul_pos hL₂_pos_real (hten_pd.2 v hv)
    have hdom_all : ∀ i : Fin h,
        V * X i * Vᴴ ≼ₗ ((L₂ : ℝ) : ℂ) • (Y i ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ)) := by
      intro i
      have hd := stinespring_isometry_loewner_domination V hVhV (hX i).isPSD
      rwa [hV_ptr (X i)] at hd
    calc
      F.eval hL₁ X = F.eval hD (fun i => V * X i * Vᴴ) := hiso_X.symm
      _ ≤ F.eval hD (fun i => ((L₂ : ℝ) : ℂ) • (Y i ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ))) :=
        hmono hD hVXV_pd hRHS_pd hdom_all
      _ = (L₂ : ℝ) * (r : ℝ) * F.eval hL₂ Y := by
        rw [F.homog_uniform_pos hD (fun i => (hY i).matTensor (isPD_one r)) hL₂_pos_real,
            F.eval_tensor_one hL₂ hr hY, ← mul_assoc]
      _ = (((L₁ * L₂ ^ 2 : ℕ) : ℝ)) * F.eval hL₂ Y := by rw [hdim_mul_eq]
  · -- Case 2 (`1 - P_V ≠ 0`): extend `V` to a square unitary `W_dil = [V | V_perp]` on `ℂ^D`,
    -- pad with `(ε_k • 1_{k_comp})`, dominate via `μ₀` into `((1 + δ_k) * L₂) • (Y_i ⊗ₘ 1_r)`,
    -- and send `δ_k = 1 / (k + 1) → 0`!
    let k_comp : ℕ := orthProjRank (1 - P_V) hPV_orth.sub_one
    have hk_pos : 0 < k_comp := hPV_orth.sub_one.rank_pos_of_ne_zero hcomp0
    let V_perp : Matrix (Fin D) (Fin k_comp) ℂ := orthProjRangeIsometry hPV_orth.sub_one
    rcases orthProjRangeIsometry_props hPV_orth.sub_one with ⟨hVp_iso, hVp_proj, h1PV_Vp⟩
    have hV_Vp : Vᴴ * V_perp = 0 := by
      have h1 : P_V * V_perp = 0 := by
        calc
          P_V * V_perp = V_perp - (1 - P_V) * V_perp := by
            rw [Matrix.sub_mul, Matrix.one_mul]; abel
          _ = V_perp - V_perp := by rw [h1PV_Vp]
          _ = 0 := sub_self _
      calc
        Vᴴ * V_perp = (Vᴴ * V) * (Vᴴ * V_perp) := by rw [hVhV, Matrix.one_mul]
        _ = Vᴴ * (P_V * V_perp) := by dsimp only [P_V]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h1, Matrix.mul_zero]
    have hVp_V : V_perpᴴ * V = 0 := by
      have h := congrArg Matrix.conjTranspose hV_Vp
      rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at h
    let V_D : Matrix (Fin D) (Fin L₁) ℂ := V
    let W_dil : Matrix (Fin D) (Fin (L₁ + k_comp)) ℂ := hcatMat V_D V_perp
    have hW_WW : W_dil * W_dilᴴ = 1 := by
      dsimp only [W_dil, V_D]
      rw [hcatMat_mul_conj, hVp_proj]
      dsimp only [P_V]; abel
    have hW_hW : W_dilᴴ * W_dil = 1 := by
      dsimp only [W_dil, V_D]
      have h1 : (hcatMat V_D V_perp)ᴴ * (1 : Matrix (Fin D) (Fin D) ℂ) * hcatMat V_D V_perp =
          (V_Dᴴ * (1 : Matrix (Fin D) (Fin D) ℂ) * V_D) ⊕ₘ
            (V_perpᴴ * (1 : Matrix (Fin D) (Fin D) ℂ) * V_perp) :=
        hcatMat_conj_mul_hcatMat V_D V_perp (1 : Matrix (Fin D) (Fin D) ℂ)
          (by rw [Matrix.mul_one]; exact hV_Vp)
          (by rw [Matrix.mul_one]; exact hVp_V)
      rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, hVhV, hVp_iso, matDirectSum_one] at h1
      exact h1
    have hdim_sum : L₁ + k_comp = D := by
      have htr1 : Matrix.trace (W_dil * W_dilᴴ) = (D : ℂ) := by
        rw [hW_WW, Matrix.trace_one, Fintype.card_fin]
      have htr2 : Matrix.trace (W_dil * W_dilᴴ) = ((L₁ + k_comp : ℕ) : ℂ) := by
        rw [Matrix.trace_mul_comm W_dil (W_dilᴴ), hW_hW, Matrix.trace_one, Fintype.card_fin]
      exact Nat.cast_injective (R := ℂ) (htr2.symm.trans htr1)
    have hW_pad : ∀ (A : Matrix (Fin L₁) (Fin L₁) ℂ) (c : ℂ),
        W_dil * (A ⊕ₘ (c • (1 : Matrix (Fin k_comp) (Fin k_comp) ℂ))) * W_dilᴴ =
          V * A * Vᴴ + c • (1 - P_V) := by
      intro A c
      have hmid : W_dilᴴ * (V * A * Vᴴ + c • (1 - P_V)) * W_dil =
          A ⊕ₘ (c • (1 : Matrix (Fin k_comp) (Fin k_comp) ℂ)) := by
        let M_t := V * A * Vᴴ + c • (1 - P_V)
        have h12 : Vᴴ * M_t * V_perp = 0 := by
          dsimp only [M_t]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          have ha : Vᴴ * (V * A * Vᴴ) * V_perp = (Vᴴ * V) * A * (Vᴴ * V_perp) := by
            simp only [Matrix.mul_assoc]
          have hb : Vᴴ * (1 - P_V) * V_perp = Vᴴ * ((1 - P_V) * V_perp) := by
            simp only [Matrix.mul_assoc]
          have hVP0 : Vᴴ * V_perp = 0 := hV_Vp
          rw [ha, hVP0, Matrix.mul_zero, zero_add, hb, h1PV_Vp, hVP0, smul_zero]
        have h21 : V_perpᴴ * M_t * V = 0 := by
          dsimp only [M_t]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          have ha : V_perpᴴ * (V * A * Vᴴ) * V = (V_perpᴴ * V) * A * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
          have hb : V_perpᴴ * (1 - P_V) * V = ((1 - P_V) * V_perp)ᴴ * V := by
            rw [conjTranspose_mul, hPV_orth.sub_one.1.eq]
          rw [ha, hVp_V, Matrix.zero_mul, Matrix.zero_mul, zero_add, hb, h1PV_Vp, hVp_V, smul_zero]
        have h11 : Vᴴ * M_t * V = A := by
          dsimp only [M_t]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          have ha : Vᴴ * (V * A * Vᴴ) * V = (Vᴴ * V) * A * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
          have hb : Vᴴ * (1 - P_V) * V = Vᴴ * V - (Vᴴ * V) * (Vᴴ * V) := by
            dsimp only [P_V]
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
          rw [ha, hb, hVhV, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
              sub_self, smul_zero, add_zero]
        have h22 : V_perpᴴ * M_t * V_perp = c • (1 : Matrix (Fin k_comp) (Fin k_comp) ℂ) := by
          dsimp only [M_t]
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          have ha : V_perpᴴ * (V * A * Vᴴ) * V_perp = (V_perpᴴ * V) * A * (Vᴴ * V_perp) := by
            simp only [Matrix.mul_assoc]
          have hb : V_perpᴴ * (1 - P_V) * V_perp = V_perpᴴ * ((1 - P_V) * V_perp) := by
            simp only [Matrix.mul_assoc]
          rw [ha, hVp_V, Matrix.zero_mul, Matrix.zero_mul, zero_add, hb, h1PV_Vp, hVp_iso]
        have hcat := hcatMat_conj_mul_hcatMat V V_perp M_t h12 h21
        rwa [h11, h22] at hcat
      calc
        W_dil * (A ⊕ₘ (c • 1)) * W_dilᴴ
            = W_dil * (W_dilᴴ * (V * A * Vᴴ + c • (1 - P_V)) * W_dil) * W_dilᴴ := by rw [hmid]
        _ = (W_dil * W_dilᴴ) * (V * A * Vᴴ + c • (1 - P_V)) * (W_dil * W_dilᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = V * A * Vᴴ + c • (1 - P_V) := by rw [hW_WW, Matrix.one_mul, Matrix.mul_one]
    -- Sequence `δ_k = 1 / (k + 1) → 0` and `ε_k = δ_k * L₂ * μ₀ > 0`!
    let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => by dsimp only [δ]; positivity
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hstep_k : ∀ k : ℕ,
        F.eval hL₁ X ≤ (1 + δ k) * ((L₂ : ℝ) * (r : ℝ)) * F.eval hL₂ Y := by
      intro k
      let ε_k : ℝ := δ k * (L₂ : ℝ) * μ₀
      have hεk_pos : 0 < ε_k := mul_pos (mul_pos (hδ_pos k) hL₂_pos_real) hμ₀_pos
      let E_pad : Experiment h k_comp := fun _ => ((ε_k : ℝ) : ℂ) • 1
      have hEpad_pd : IsPDExperiment E_pad := by
        intro _
        refine ⟨((isPSD_one k_comp).smul_real (le_of_lt hεk_pos)).1, fun v hv => ?_⟩
        dsimp only [E_pad]; rw [vecQuad_smul_real]
        exact mul_pos hεk_pos ((isPD_one k_comp).2 v hv)
      let X_pad : Experiment h (L₁ + k_comp) := fun i => X i ⊕ₘ E_pad i
      have hXpad_pd : IsPDExperiment X_pad := fun i => isPD_matDirectSum (hX i) (hEpad_pd i)
      let X_dil : Experiment h D := fun i => V * X i * Vᴴ + ((ε_k : ℝ) : ℂ) • (1 - P_V)
      have hXdil_eq : (fun i => W_dil * X_pad i * W_dilᴴ) = X_dil := by
        funext i; exact hW_pad (X i) ((ε_k : ℝ) : ℂ)
      have hXdil_pd : IsPDExperiment X_dil := by
        intro i
        rw [← congrFun hXdil_eq i]
        have hWH : (W_dilᴴ)ᴴ = W_dil := conjTranspose_conjTranspose W_dil
        have hiso_WH : (W_dilᴴ)ᴴ * W_dilᴴ = 1 := by rw [hWH]; exact hW_WW
        have h := isPD_isometry_conj (V := W_dilᴴ) (hXpad_pd i) hiso_WH
        simpa only [hWH] using h
      have hiso_pad : F.eval hD X_dil = F.eval (Nat.add_pos_left hL₁ k_comp) X_pad := by
        have h := F.iso_invariant hdim_sum hD (Nat.add_pos_left hL₁ k_comp) hXdil_pd hW_WW hW_hW
        have hrec : (fun i => W_dilᴴ * X_dil i * W_dil) = X_pad := by
          funext i
          rw [← congrFun hXdil_eq i]
          calc
            W_dilᴴ * (W_dil * X_pad i * W_dilᴴ) * W_dil
                = (W_dilᴴ * W_dil) * X_pad i * (W_dilᴴ * W_dil) := by simp only [Matrix.mul_assoc]
            _ = X_pad i := by rw [hW_hW, Matrix.one_mul, Matrix.mul_one]
        rw [hrec] at h
        exact h.symm
      let c_k : ℝ := (1 + δ k) * (L₂ : ℝ)
      have hck_pos : 0 < c_k := mul_pos (by linarith [hδ_pos k]) hL₂_pos_real
      let Y_dom : Experiment h D :=
        fun i => ((c_k : ℝ) : ℂ) • (Y i ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ))
      have hYdom_pd : IsPDExperiment Y_dom := by
        intro i
        have hten_pd := (hY i).matTensor (isPD_one r)
        refine ⟨(hten_pd.isPSD.smul_real (le_of_lt hck_pos)).1, fun v hv => ?_⟩
        dsimp only [Y_dom]; rw [vecQuad_smul_real]
        exact mul_pos hck_pos (hten_pd.2 v hv)
      have hXdil_le_Ydom : ∀ i : Fin h, X_dil i ≼ₗ Y_dom i := by
        intro i
        -- 1) `(1 - P_V) ≼ₗ 1_D`, so `X_dil i ≼ₗ V * X i * Vᴴ + ε_k • 1_D`
        have h1 : X_dil i ≼ₗ V * X i * Vᴴ + ((ε_k : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          dsimp only [X_dil]
          have hsub : (V * X i * Vᴴ + ((ε_k : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) -
              (V * X i * Vᴴ + ((ε_k : ℝ) : ℂ) • (1 - P_V)) =
              ((ε_k : ℝ) : ℂ) • P_V := by
            ext p q
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [LoewnerLE, hsub]
          exact hPV_orth.isPSD.smul_real (le_of_lt hεk_pos)
        -- 2) Theorem E gives `V * X i * Vᴴ ≼ₗ L₂ • (Y i ⊗ₘ 1_r)`
        have hE := stinespring_isometry_loewner_domination V hVhV (hX i).isPSD
        rw [hV_ptr (X i)] at hE
        -- 3) `ε_k • 1_D = (δ k * L₂) • (μ₀ • 1_D) ≼ₗ (δ k * L₂) • (Y i ⊗ₘ 1_r)`
        have hδL₂_pos : 0 ≤ δ k * (L₂ : ℝ) := mul_nonneg (le_of_lt (hδ_pos k)) (le_of_lt hL₂_pos_real)
        have hslack : ((ε_k : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≼ₗ
            (((δ k * (L₂ : ℝ) : ℝ)) : ℂ) • (Y i ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ)) := by
          have hsub : (((δ k * (L₂ : ℝ) : ℝ)) : ℂ) • (Y i ⊗ₘ (1 : Matrix (Fin r) (Fin r) ℂ)) -
              ((ε_k : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) =
              (((δ k * (L₂ : ℝ) : ℝ)) : ℂ) •
                ((Y i ⊗ₘ 1) - ((μ₀ : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
            dsimp only [ε_k]
            rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
          rw [LoewnerLE, hsub]
          exact (hμ₀_dom i).smul_real hδL₂_pos
        have h2 : V * X i * Vᴴ + ((ε_k : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) ≼ₗ Y_dom i := by
          have hsub : Y_dom i - (V * X i * Vᴴ + ((ε_k : ℝ) : ℂ) • 1) =
              (((L₂ : ℝ) : ℂ) • (Y i ⊗ₘ 1) - V * X i * Vᴴ) +
                ((((δ k * (L₂ : ℝ) : ℝ)) : ℂ) • (Y i ⊗ₘ 1) - ((ε_k : ℝ) : ℂ) • 1) := by
            dsimp only [Y_dom, c_k]
            ext p q
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
          rw [LoewnerLE, hsub]
          exact hE.add hslack
        exact h1.trans h2
      calc
        F.eval hL₁ X ≤ F.eval hL₁ X + F.eval hk_pos E_pad :=
          le_add_of_nonneg_right (F.eval_nonneg hk_pos hEpad_pd)
        _ = F.eval (Nat.add_pos_left hL₁ k_comp) X_pad :=
          (F.directSum_add hL₁ hk_pos hX hEpad_pd).symm
        _ = F.eval hD X_dil := hiso_pad.symm
        _ ≤ F.eval hD Y_dom := hmono hD hXdil_pd hYdom_pd hXdil_le_Ydom
        _ = (1 + δ k) * ((L₂ : ℝ) * (r : ℝ)) * F.eval hL₂ Y := by
          dsimp only [Y_dom]
          rw [F.homog_uniform_pos hD (fun i => (hY i).matTensor (isPD_one r)) hck_pos,
              F.eval_tensor_one hL₂ hr hY]
          dsimp only [c_k]; ring
    have ht_lim : Tendsto
        (fun k : ℕ => (1 + δ k) * ((L₂ : ℝ) * (r : ℝ)) * F.eval hL₂ Y)
        atTop (𝓝 (((L₁ * L₂ ^ 2 : ℕ) : ℝ) * F.eval hL₂ Y)) := by
      have h1 : Tendsto (fun k : ℕ => 1 + δ k) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hδ_tendsto
      have h2 := (h1.mul (tendsto_const_nhds (x := (L₂ : ℝ) * (r : ℝ)))).mul
        (tendsto_const_nhds (x := F.eval hL₂ Y))
      have hlim_eq : (1 + 0) * ((L₂ : ℝ) * (r : ℝ)) * F.eval hL₂ Y =
          (((L₁ * L₂ ^ 2 : ℕ) : ℝ)) * F.eval hL₂ Y := by
        rw [add_zero, one_mul, hdim_mul_eq]
      rwa [hlim_eq] at h2
    exact ge_of_tendsto ht_lim (Eventually.of_forall hstep_k)

/-- **Theorem F (Converse Direction: Slotwise Loewner Monotonicity `⟹` Global `CPTPMap` Monotonicity)**:
    Compresses `N = k + 1` copies of both the input experiment `X^{⊗ N}` and output experiment
    `(Φ(X))^{⊗ N}` via permutation-invariant block trees (`compDim ≤ (N + 1)^{d²}`), applies
    `single_shot_dim_bound_of_slotwise_loewner` to the compressed channel `Ψ_N`, and extracts the
    `N`-th root as `N → ∞` to eliminate `(N + 1)^{d₁² + 2 d₂²}`! -/
theorem cptp_data_processing_of_slotwise_loewner_mono {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) (hmono : IsSlotwiseLoewnerMonotone F) :
    IsCPTPDataProcessingMonotone F := by
  intro d₁ d₂ hd₁ hd₂ X hX Φ hY
  let Y : Experiment h d₂ := fun i => Φ.apply (X i)
  let α_exp : ℝ := ((d₁ ^ 2 + 2 * d₂ ^ 2 : ℕ) : ℝ)
  have hstep_N : ∀ k : ℕ,
      F.eval hd₁ X ≤
        (((1 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ α_exp)) ^ (1 / ((k + 1 : ℕ) : ℝ))) *
          F.eval hd₂ Y := by
    intro k
    let N : ℕ := k + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    rcases exists_symSubalg_unitary_block_compression d₁ N hd₁ with ⟨C_in, hLin_le⟩
    rcases exists_symSubalg_unitary_block_compression d₂ N hd₂ with ⟨C_out, hLout_le⟩
    have hmatPow_pd : ∀ {d : ℕ} {E : Experiment h d}, IsPDExperiment E →
        ∀ n : ℕ, IsPDExperiment (expTensorPow E n) := by
      intro d E hE n
      induction n with
      | zero => intro _; exact isPD_one 1
      | succ n ih => intro i; exact (ih i).matTensor (hE i)
    have hXN_pd : IsPDExperiment (expTensorPow X N) := hmatPow_pd hX N
    have hYN_pd : IsPDExperiment (expTensorPow Y N) := hmatPow_pd hY N
    have hXN_sym : ∀ i : Fin h, matTensorPow (X i) N ∈ symSubalg d₁ N :=
      fun i => matTensorPow_mem_symSubalg (X i) N
    have hYN_sym : ∀ i : Fin h, matTensorPow (Y i) N ∈ symSubalg d₂ N :=
      fun i => matTensorPow_mem_symSubalg (Y i) N
    let f_in : Fin h → ∀ ℓ : C_in.tree.LeafIdx,
        Matrix (Fin (C_in.tree.leafDim ℓ)) (Fin (C_in.tree.leafDim ℓ)) ℂ :=
      fun i ℓ => (C_in.V_leaf ℓ)ᴴ * matTensorPow (X i) N * C_in.V_leaf ℓ
    let f_out : Fin h → ∀ ℓ : C_out.tree.LeafIdx,
        Matrix (Fin (C_out.tree.leafDim ℓ)) (Fin (C_out.tree.leafDim ℓ)) ℂ :=
      fun i ℓ => (C_out.V_leaf ℓ)ᴴ * matTensorPow (Y i) N * C_out.V_leaf ℓ
    have hfin_pd : ∀ i ℓ, IsPD (f_in i ℓ) :=
      fun i ℓ => isPD_isometry_conj (hXN_pd i) (C_in.hV_iso ℓ)
    have hfout_pd : ∀ i ℓ, IsPD (f_out i ℓ) :=
      fun i ℓ => isPD_isometry_conj (hYN_pd i) (C_out.hV_iso ℓ)
    let X_comp : Experiment h C_in.tree.compDim := fun i => C_in.tree.evalCompWeighted (f_in i)
    let Y_comp : Experiment h C_out.tree.compDim := fun i => C_out.tree.evalCompWeighted (f_out i)
    have hXcomp_pd : IsPDExperiment X_comp :=
      fun i => C_in.tree.isPD_evalCompWeighted (f_in i) (hfin_pd i)
    have hYcomp_pd : IsPDExperiment Y_comp :=
      fun i => C_out.tree.isPD_evalCompWeighted (f_out i) (hfout_pd i)
    -- `F(X_comp) = F(X) ^ N` and `F(Y_comp) = F(Y) ^ N` WITHOUT data processing!
    have hFX_comp : F.eval C_in.tree.compDim_pos X_comp = (F.eval hd₁ X) ^ N := by
      dsimp only [X_comp]
      rw [C_in.tree.experimentFunctional_evalCompWeighted_eq_evalFull F f_in hfin_pd]
      have hfull_eq : (fun i => C_in.tree.evalFull (f_in i)) =
          fun i => C_in.Wᴴ * expTensorPow X N i * C_in.W := by
        funext i; exact (C_in.unitary_block_eq (hXN_sym i)).symm
      have hiso := F.iso_invariant C_in.hfullDim (pow_pos hd₁ N) C_in.tree.fullDim_pos
        hXN_pd C_in.hWWh C_in.hWhW
      rw [hfull_eq, hiso]
      exact F.eval_expTensorPow_pos hd₁ hX k
    have hFY_comp : F.eval C_out.tree.compDim_pos Y_comp = (F.eval hd₂ Y) ^ N := by
      dsimp only [Y_comp]
      rw [C_out.tree.experimentFunctional_evalCompWeighted_eq_evalFull F f_out hfout_pd]
      have hfull_eq : (fun i => C_out.tree.evalFull (f_out i)) =
          fun i => C_out.Wᴴ * expTensorPow Y N i * C_out.W := by
        funext i; exact (C_out.unitary_block_eq (hYN_sym i)).symm
      have hiso := F.iso_invariant C_out.hfullDim (pow_pos hd₂ N) C_out.tree.fullDim_pos
        hYN_pd C_out.hWWh C_out.hWhW
      rw [hfull_eq, hiso]
      exact F.eval_expTensorPow_pos hd₂ hY k
    -- Compressed physical channel `Ψ_N : CPTPMap C_in.tree.compDim C_out.tree.compDim`!
    let Ψ_N : CPTPMap C_in.tree.compDim C_out.tree.compDim :=
      C_out.compress.comp ((Φ.tensorPow N).comp C_in.recover)
    have hΨN_map : (fun i => Ψ_N.apply (X_comp i)) = Y_comp := by
      funext i
      dsimp only [Ψ_N, X_comp, Y_comp, f_in, f_out]
      rw [CPTPMap.comp_apply, CPTPMap.comp_apply,
          ← C_in.compress_block_eq (hXN_sym i),
          C_in.round_trip (hXN_sym i),
          CPTPMap.tensorPow_apply,
          C_out.compress_block_eq (hYN_sym i)]
    have hΨN_pd : IsPDExperiment (fun i => Ψ_N.apply (X_comp i)) := by
      rwa [hΨN_map]
    have hsingle := single_shot_dim_bound_of_slotwise_loewner F hmono
      C_in.tree.compDim_pos C_out.tree.compDim_pos hXcomp_pd Ψ_N hΨN_pd
    rw [hΨN_map, hFX_comp, hFY_comp] at hsingle
    -- Bound `C_in.tree.compDim * C_out.tree.compDim ^ 2 ≤ (k + 2) ^ (d₁ ^ 2 + 2 * d₂ ^ 2)`!
    have hpoly_nat : C_in.tree.compDim * C_out.tree.compDim ^ 2 ≤
        (k + 2) ^ (d₁ ^ 2 + 2 * d₂ ^ 2) := by
      have hN1 : N + 1 = k + 2 := rfl
      rw [hN1] at hLin_le hLout_le
      calc
        C_in.tree.compDim * C_out.tree.compDim ^ 2
            ≤ (k + 2) ^ (d₁ ^ 2) * ((k + 2) ^ (d₂ ^ 2)) ^ 2 :=
              Nat.mul_le_mul hLin_le (Nat.pow_le_pow_left hLout_le 2)
        _ = (k + 2) ^ (d₁ ^ 2 + 2 * d₂ ^ 2) := by
              rw [← pow_mul, mul_comm (d₂ ^ 2) 2, ← pow_add]
    have hpoly_real : (((C_in.tree.compDim * C_out.tree.compDim ^ 2 : ℕ) : ℝ)) ≤
        (1 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ α_exp) := by
      rw [one_mul]
      have hcast : (((C_in.tree.compDim * C_out.tree.compDim ^ 2 : ℕ) : ℝ)) ≤
          ((((k + 2) ^ (d₁ ^ 2 + 2 * d₂ ^ 2) : ℕ) : ℝ)) := by exact_mod_cast hpoly_nat
      rwa [Nat.cast_pow, ← Real.rpow_natCast] at hcast
    have hFX_nn : 0 ≤ F.eval hd₁ X := F.eval_nonneg hd₁ hX
    have hFY_nn : 0 ≤ F.eval hd₂ Y := F.eval_nonneg hd₂ hY
    have hpow_le : (F.eval hd₁ X) ^ N ≤
        ((1 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ α_exp)) * (F.eval hd₂ Y) ^ N :=
      le_trans hsingle (mul_le_mul_of_nonneg_right hpoly_real (pow_nonneg hFY_nn N))
    have hroot := Real.rpow_le_rpow (pow_nonneg hFX_nn N) hpow_le
      (le_of_lt (div_pos zero_lt_one hN_pos))
    have hlhs_rt : ((F.eval hd₁ X) ^ N) ^ (1 / (N : ℝ)) = F.eval hd₁ X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hFX_nn,
          mul_one_div_cancel (ne_of_gt hN_pos), Real.rpow_one]
    have hrhs_rt :
        (((1 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ α_exp)) * (F.eval hd₂ Y) ^ N) ^ (1 / (N : ℝ)) =
        (((1 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ α_exp)) ^ (1 / (N : ℝ))) * F.eval hd₂ Y := by
      have hfac_nn : 0 ≤ (1 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ α_exp) :=
        mul_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      rw [Real.mul_rpow hfac_nn (pow_nonneg hFY_nn N),
          ← Real.rpow_natCast (F.eval hd₂ Y) N, ← Real.rpow_mul hFY_nn,
          mul_one_div_cancel (ne_of_gt hN_pos), Real.rpow_one]
    rwa [hlhs_rt, hrhs_rt] at hroot
  have ht_lim : Tendsto
      (fun k : ℕ => (((1 : ℝ) * (((k + 2 : ℕ) : ℝ) ^ α_exp)) ^ (1 / ((k + 1 : ℕ) : ℝ))) *
        F.eval hd₂ Y)
      atTop (𝓝 (F.eval hd₂ Y)) := by
    have h1 := (tendsto_const_mul_poly_nth_root_one (α := α_exp) zero_lt_one).mul
      (tendsto_const_nhds (x := F.eval hd₂ Y))
    simpa using h1
  exact ge_of_tendsto ht_lim (Eventually.of_forall hstep_N)

/-- **Theorem F (`slotwise_loewner_mono_iff_cptp_data_processing`)**:
    For EVERY positive-definite-domain experiment functional `F : ExperimentFunctional h w`
    (nonnegative, jointly unitarily invariant, direct-sum additive, tensor-product multiplicative,
    and homogeneous of normalized nonnegative power weights `w_i ≥ 0`, `∑_i w_i = 1`),
    slotwise Loewner monotonicity is equivalent to global common `CPTPMap` data-processing
    monotonicity! -/
theorem slotwise_loewner_mono_iff_cptp_data_processing {h : ℕ} {w : Fin h → ℝ}
    (F : ExperimentFunctional h w) :
    IsSlotwiseLoewnerMonotone F ↔ IsCPTPDataProcessingMonotone F :=
  ⟨cptp_data_processing_of_slotwise_loewner_mono F,
   slotwise_loewner_mono_of_cptp_data_processing F⟩

end CatalystCenterPetz
