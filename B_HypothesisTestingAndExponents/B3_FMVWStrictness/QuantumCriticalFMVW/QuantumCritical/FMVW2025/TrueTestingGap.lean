module

public import QuantumCritical.FMVW2025.CircleHarmonic

/-!
# Matrix-Level Finite-`n` Exponential Decay & FMVW Double Strictness (`TrueTestingGap.lean`)

This module completes Pillar 2 (`QuantumCritical/FMVW2025`) by connecting the explicit rational
completing-the-square circle certificate `M_cts` (`M_cts^{⊗ n} ≼ₗ (P_alt^{⊗ n} + Q_alt^{⊗ n})^{1/2}`
from `CircleHarmonic.lean`) with dyadic operator monotonicity (`h = 2⁻¹⁵ = 1 / 32768`),
matrix Schatten–Hölder duality, and an elementary sub-stochastic Jensen inequality for measurement
effects `0 ≼ₗ T_n ≼ₗ I` on `(ℂ²)^{⊗ n}`.

## Main Theorems

1. `trace_effect_pow_le_trace_mul`:
   For any `d`, any `Γ ≻ 0`, any measurement effect `0 ≼ₗ T ≼ₗ I`, and any integer `m ≥ 1`,
   `Tr((Γ^{1/(2m)} T Γ^{1/(2m)})^m).re ≤ Tr(Γ T).re`.
2. `true_composite_testing_exp_decay`:
   For every exponent `r ∈ [132014 / 1000000, 132023 / 1000000]`, every block length `n ≥ 1`, and
   every measurement effect `0 ≼ₗ T_n ≼ₗ I` on `(ℂ²)^{⊗ n}`, if
   `max(Tr(P_alt^{⊗ n} T_n).re, Tr(Q_alt^{⊗ n} T_n).re) ≤ exp(-n r)`, then
   `Tr(ρ₁^{⊗ n} T_n).re ≤ 2^{1 / 30001} * exp(-353 * n / 538667955000)`.
3. `q15_fmvw_double_strictness_master`:
   On the same four rational full-rank Pauli qubit states `ρ₁, ρ₂, P, Q` and across the entire
   closed rational exponent interval `r ∈ [132014 / 1000000, 132023 / 1000000]`, BOTH published
   composite hypothesis testing bounds of Fawzi–Mosonyi–Verhagen–Wilde (`arXiv:2503.13379` §X,
   (X.168) and (X.169)) are simultaneously strictly loose:
   - True direct error exponent `= 0 < 1 / 4999950000 < fmvwDirectBound r`;
   - Published strong-converse bound `fmvwStrongConvSup = 0` on both `ρ₁, ρ₂` for all `t`, while
     the true composite strong-converse exponent is at least `353 / 538667955000 > 5 × 10⁻¹⁰ > 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumCritical

open Matrix BigOperators Filter Topology
open scoped ComplexConjugate ComplexOrder

/-! ## 1. Quantum Measurement Effects & Sub-Stochastic Power Contraction -/

/-- Quantum measurement effect `0 ≼ₗ T ≼ₗ I` on `ℂ^d` (POVM element accepting the null hypothesis). -/
def IsEffect {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPSD T ∧ T ≼ₗ (1 : Matrix (Fin d) (Fin d) ℂ)

lemma isEffect_zero (d : ℕ) : IsEffect (0 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨isPSD_zero d, by simpa [LoewnerLE] using isPSD_one d⟩

lemma isEffect_smul_one (d : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsEffect (((c : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  refine ⟨(isPSD_one d).smul_real hc0, ?_⟩
  rw [LoewnerLE]
  have hsub : (1 : Matrix (Fin d) (Fin d) ℂ) - ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (((1 - c : ℝ)) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j; simp; ring
  rw [hsub]
  exact (isPSD_one d).smul_real (sub_nonneg.mpr hc1)

/-- Cyclic trace identity for positive integer powers:
    `Tr((C * Cᴴ)^m) = Tr((Cᴴ * C)^m)` for every `m ≥ 1`. -/
lemma trace_mul_conjTranspose_pow_eq {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) :
    ∀ {m : ℕ}, 1 ≤ m → Matrix.trace ((C * Cᴴ) ^ m) = Matrix.trace ((Cᴴ * C) ^ m) := by
  have hinter : ∀ k : ℕ, ((C * Cᴴ) ^ k) * C = C * ((Cᴴ * C) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((C * Cᴴ) ^ (k + 1)) * C
          = (((C * Cᴴ) ^ k) * C) * (Cᴴ * C) := by
            rw [pow_succ]; simp only [Matrix.mul_assoc]
        _ = C * (((Cᴴ * C) ^ k) * (Cᴴ * C)) := by
            rw [ih]; simp only [Matrix.mul_assoc]
        _ = C * ((Cᴴ * C) ^ (k + 1)) := by rw [← pow_succ]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  calc Matrix.trace ((C * Cᴴ) ^ (k + 1))
      = Matrix.trace ((((C * Cᴴ) ^ k) * C) * Cᴴ) := by
        rw [pow_succ]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (C * (((Cᴴ * C) ^ k) * Cᴴ)) := by
        rw [hinter k]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((((Cᴴ * C) ^ k) * Cᴴ) * C) := Matrix.trace_mul_comm C _
    _ = Matrix.trace ((Cᴴ * C) ^ (k + 1)) := by
        simp only [Matrix.mul_assoc, ← pow_succ]

/-- Elementary discrete power-convexity / Chebyshev inequality for arbitrary finite sums:
    if `p_i ≥ 0` and `x_i ≥ 0`, then for all `m ≥ 1`,
    `(∑ i, p_i x_i)^m ≤ (∑ i, p_i)^{m - 1} * (∑ i, p_i x_i^m)`. -/
private lemma sum_mul_pow_le {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∀ {m : ℕ}, 1 ≤ m →
      (∑ i ∈ s, p i * x i) ^ m ≤ (∑ i ∈ s, p i) ^ (m - 1) * (∑ i ∈ s, p i * (x i) ^ m) := by
  have hcheb : ∀ k : ℕ,
      (∑ i ∈ s, p i * (x i) ^ k) * (∑ j ∈ s, p j * x j) ≤
      (∑ j ∈ s, p j) * (∑ i ∈ s, p i * (x i) ^ (k + 1)) := by
    intro k
    have hpair : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
        p i * p j * ((x i) ^ k - (x j) ^ k) * (x i - x j) := by
      refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
      have hpp : 0 ≤ p i * p j := mul_nonneg (hp i hi) (hp j hj)
      have hxx : 0 ≤ ((x i) ^ k - (x j) ^ k) * (x i - x j) := by
        rcases le_total (x i) (x j) with hle | hge
        · have hpk : (x i) ^ k ≤ (x j) ^ k := pow_le_pow_left₀ (hx i hi) hle k
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpk) (sub_nonpos.mpr hle)
        · have hpk : (x j) ^ k ≤ (x i) ^ k := pow_le_pow_left₀ (hx j hj) hge k
          exact mul_nonneg (sub_nonneg.mpr hpk) (sub_nonneg.mpr hge)
      nlinarith
    have hid : (∑ i ∈ s, ∑ j ∈ s, p i * p j * ((x i) ^ k - (x j) ^ k) * (x i - x j)) =
        2 * ((∑ j ∈ s, p j) * (∑ i ∈ s, p i * (x i) ^ (k + 1)) -
          (∑ i ∈ s, p i * (x i) ^ k) * (∑ j ∈ s, p j * x j)) := by
      have hexp : ∀ i j : ι,
          p i * p j * ((x i) ^ k - (x j) ^ k) * (x i - x j) =
          (p i * (x i) ^ (k + 1)) * p j + p i * (p j * (x j) ^ (k + 1)) -
          (p i * (x i) ^ k) * (p j * x j) - (p i * x i) * (p j * (x j) ^ k) := by
        intro i j; rw [pow_succ, pow_succ]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ i ∈ s, ∑ j ∈ s, (p i * (x i) ^ (k + 1)) * p j) =
          (∑ j ∈ s, p j) * (∑ i ∈ s, p i * (x i) ^ (k + 1)) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, mul_comm]
      have h2 : (∑ i ∈ s, ∑ j ∈ s, p i * (p j * (x j) ^ (k + 1))) =
          (∑ j ∈ s, p j) * (∑ i ∈ s, p i * (x i) ^ (k + 1)) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      have h3 : (∑ i ∈ s, ∑ j ∈ s, (p i * (x i) ^ k) * (p j * x j)) =
          (∑ i ∈ s, p i * (x i) ^ k) * (∑ j ∈ s, p j * x j) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      have h4 : (∑ i ∈ s, ∑ j ∈ s, (p i * x i) * (p j * (x j) ^ k)) =
          (∑ i ∈ s, p i * (x i) ^ k) * (∑ j ∈ s, p j * x j) := by
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, mul_comm]
      rw [h1, h2, h3, h4]
      ring
    linarith
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, pow_one, one_mul, le_refl]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hstep := ih hk1
    simp only [Nat.add_sub_cancel] at hstep ⊢
    have hsum_nn : 0 ≤ ∑ j ∈ s, p j * x j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj) (hx j hj)
    have hSp_nn : 0 ≤ (∑ i ∈ s, p i) ^ k :=
      pow_nonneg (Finset.sum_nonneg fun i hi => hp i hi) k
    calc (∑ i ∈ s, p i * x i) ^ (k + 1 + 1)
        = (∑ i ∈ s, p i * x i) ^ (k + 1) * (∑ j ∈ s, p j * x j) := by rw [pow_succ]
      _ ≤ ((∑ i ∈ s, p i) ^ k * (∑ i ∈ s, p i * (x i) ^ (k + 1))) *
            (∑ j ∈ s, p j * x j) :=
          mul_le_mul_of_nonneg_right hstep hsum_nn
      _ = (∑ i ∈ s, p i) ^ k *
            ((∑ i ∈ s, p i * (x i) ^ (k + 1)) * (∑ j ∈ s, p j * x j)) := by ring
      _ ≤ (∑ i ∈ s, p i) ^ k *
            ((∑ j ∈ s, p j) * (∑ i ∈ s, p i * (x i) ^ (k + 1 + 1))) :=
          mul_le_mul_of_nonneg_left (hcheb (k + 1)) hSp_nn
      _ = (∑ i ∈ s, p i) ^ (k + 1) * (∑ i ∈ s, p i * (x i) ^ (k + 1 + 1)) := by
          rw [pow_succ]; ring

/-- Natural-number power agrees with `matPow` for arbitrary positive-semidefinite matrices
    whenever `m ≥ 1` (`0 ^ (m : ℝ) = 0 = 0 ^ m`). -/
lemma matPow_nat_of_isPSD {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ}
    (hB : IsPSD B) : ∀ m : ℕ, matPow hB.1 (m : ℝ) = B ^ m := by
  intro m
  let U : Matrix (Fin d) (Fin d) ℂ := hB.1.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hB.1
  have hU2 : Uᴴ * U = 1 := conjTranspose_mul_eigenvectorUnitary hB.1
  have hB_eq : B = U * Matrix.diagonal (fun i => ((hB.1.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    (spectral_decomp_eq hB.1).symm
  have hpow_diag : ∀ k : ℕ,
      B ^ k = U * Matrix.diagonal (fun i => (((hB.1.eigenvalues i) ^ k : ℝ) : ℂ)) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Complex.ofReal_one, diagonal_one, Matrix.mul_one, hU1]
    | succ k ih =>
      calc B ^ (k + 1)
          = B ^ k * B := pow_succ B k
        _ = (U * Matrix.diagonal (fun i => (((hB.1.eigenvalues i) ^ k : ℝ) : ℂ)) * Uᴴ) *
              (U * Matrix.diagonal (fun i => ((hB.1.eigenvalues i : ℝ) : ℂ)) * Uᴴ) := by
            rw [ih]; exact congrArg (_ * ·) hB_eq
        _ = U * (Matrix.diagonal (fun i => (((hB.1.eigenvalues i) ^ k : ℝ) : ℂ)) *
              (Uᴴ * U) *
              Matrix.diagonal (fun i => ((hB.1.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (((hB.1.eigenvalues i) ^ (k + 1) : ℝ) : ℂ)) * Uᴴ := by
            rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2
            refine congrArg Matrix.diagonal (funext fun i => ?_)
            rw [← Complex.ofReal_mul, ← pow_succ]
  rw [hpow_diag m]
  unfold matPow matCFC
  congr 2
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  dsimp only
  rw [Real.rpow_natCast]

/-- **Effect Power Contraction Theorem**:
    For any `Γ ≻ 0`, any measurement effect `0 ≼ₗ T ≼ₗ I`, and any `m ≥ 1`,
    `Tr((Γ^{1/(2m)} T Γ^{1/(2m)})^m).re ≤ Tr(Γ T).re`. -/
theorem trace_effect_pow_le_trace_mul {d : ℕ} {Γ T : Matrix (Fin d) (Fin d) ℂ}
    (hΓ : IsPD Γ) (hT : IsEffect T) {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.trace ((matPow hΓ.1 (1 / (2 * (m : ℝ))) * T *
      matPow hΓ.1 (1 / (2 * (m : ℝ)))) ^ m)).re ≤
    (Matrix.trace (Γ * T)).re := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  let Δ := matPow hΓ.1 (1 / (2 * (m : ℝ)))
  have hΔH : Δ.IsHermitian := isHermitian_matPow hΓ.1 _
  let K := matCFC hT.1.1 Real.sqrt
  have hKH : K.IsHermitian := isHermitian_matCFC hT.1.1 Real.sqrt
  have hK2 : K * K = T := by
    rw [matCFC_mul]
    have hcongr : matCFC hT.1.1 (fun x => Real.sqrt x * Real.sqrt x) =
        matCFC hT.1.1 (fun x => x) := by
      unfold matCFC; congr 2
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      norm_cast; exact Real.mul_self_sqrt (hT.1.eigenvalues_nonneg i)
    rw [hcongr, matCFC_id]
  let C := Δ * K
  have hCC : C * Cᴴ = Δ * T * Δ := by
    simp only [C, conjTranspose_mul, hΔH.eq, hKH.eq]
    calc (Δ * K) * (K * Δ) = Δ * (K * K) * Δ := by simp only [Matrix.mul_assoc]
      _ = Δ * T * Δ := by rw [hK2]
  have hChC : Cᴴ * C = K * matPow hΓ.1 (1 / (m : ℝ)) * K := by
    simp only [C, conjTranspose_mul, hΔH.eq, hKH.eq]
    have hΔ2 : Δ * Δ = matPow hΓ.1 (1 / (m : ℝ)) := by
      unfold Δ
      rw [matPow_add hΓ]
      congr 1; field_simp [ne_of_gt hm_pos]; ring
    calc (K * Δ) * (Δ * K) = K * (Δ * Δ) * K := by simp only [Matrix.mul_assoc]
      _ = K * matPow hΓ.1 (1 / (m : ℝ)) * K := by rw [hΔ2]
  have htr_cyc : Matrix.trace ((Δ * T * Δ) ^ m) =
      Matrix.trace ((K * matPow hΓ.1 (1 / (m : ℝ)) * K) ^ m) := by
    rw [← hCC, ← hChC]
    exact trace_mul_conjTranspose_pow_eq C hm
  -- Work in the unitary eigenbasis `U` of `Γ`!
  let U : Matrix (Fin d) (Fin d) ℂ := hΓ.1.eigenvectorUnitary
  have hUUh : U * Uᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hΓ.1
  have hUhU : Uᴴ * U = 1 := conjTranspose_mul_eigenvectorUnitary hΓ.1
  let lam : Fin d → ℝ := hΓ.1.eigenvalues
  have hlam_pos : ∀ i : Fin d, 0 < lam i := fun i => hΓ.eigenvalues_pos i
  let Droot : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => (((lam i) ^ (1 / (m : ℝ)) : ℝ) : ℂ))
  let Kt : Matrix (Fin d) (Fin d) ℂ := Uᴴ * K * U
  have hKtH : Kt.IsHermitian := by
    simp only [Kt, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hKH.eq,
      Matrix.mul_assoc]
  let Tt : Matrix (Fin d) (Fin d) ℂ := Uᴴ * T * U
  have hKt2 : Kt * Kt = Tt := by
    calc (Uᴴ * K * U) * (Uᴴ * K * U)
        = Uᴴ * (K * (U * Uᴴ) * K) * U := by simp only [Matrix.mul_assoc]
      _ = Tt := by rw [hUUh, Matrix.mul_one, hK2]
  let Y : Matrix (Fin d) (Fin d) ℂ := Kt * Droot * Kt
  have hY_psd : IsPSD Y := by
    have hD_psd : IsPSD Droot :=
      isPSD_diagonal_real (fun i => Real.rpow_nonneg (le_of_lt (hlam_pos i)) _)
    have : Y = Kt * Droot * Ktᴴ := by rw [hKtH.eq]
    rw [this]; exact hD_psd.conj Kt
  have hconj_Y : K * matPow hΓ.1 (1 / (m : ℝ)) * K = U * Y * Uᴴ := by
    change K * (U * Droot * Uᴴ) * K = U * ((Uᴴ * K * U) * Droot * (Uᴴ * K * U)) * Uᴴ
    calc K * (U * Droot * Uᴴ) * K
        = (U * Uᴴ) * K * U * Droot * Uᴴ * K * (U * Uᴴ) := by
          rw [hUUh, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * ((Uᴴ * K * U) * Droot * (Uᴴ * K * U)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
  have hpow_U : ∀ k : ℕ, (U * Y * Uᴴ) ^ k = U * (Y ^ k) * Uᴴ := by
    intro k
    induction k with
    | zero => simp [hUUh]
    | succ k ih =>
      calc (U * Y * Uᴴ) ^ (k + 1)
          = (U * (Y ^ k) * Uᴴ) * (U * Y * Uᴴ) := by rw [pow_succ, ih]
        _ = U * ((Y ^ k) * (Uᴴ * U) * Y) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Y ^ (k + 1)) * Uᴴ := by rw [hUhU, Matrix.mul_one, ← pow_succ]
  have htr_Y : Matrix.trace ((Δ * T * Δ) ^ m) = Matrix.trace (Y ^ m) := by
    rw [htr_cyc, hconj_Y, hpow_U m, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
  rw [htr_Y]
  -- Expand `Tr(Y^m).re = ∑ a, (μ_a)^m` in the unitary eigenbasis `W` of `Y`!
  let W : Matrix (Fin d) (Fin d) ℂ := hY_psd.1.eigenvectorUnitary
  have hWW : W * Wᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hY_psd.1
  have hWhW : Wᴴ * W = 1 := conjTranspose_mul_eigenvectorUnitary hY_psd.1
  let μ : Fin d → ℝ := hY_psd.1.eigenvalues
  have htr_Ym_re : (Matrix.trace (Y ^ m)).re = ∑ a : Fin d, (μ a) ^ m := by
    rw [← matPow_nat_of_isPSD hY_psd m, matPow, matCFC_trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.ofReal_re, Real.rpow_natCast]
  rw [htr_Ym_re]
  -- Sub-stochastic matrix `p a i = Complex.normSq ((Kt * W) i a)`!
  let p : Fin d → Fin d → ℝ := fun a i => Complex.normSq ((Kt * W) i a)
  have hp_nn : ∀ a i : Fin d, 0 ≤ p a i := fun a i => Complex.normSq_nonneg _
  have hμ_eq : ∀ a : Fin d, μ a = ∑ i : Fin d, p a i * (lam i) ^ (1 / (m : ℝ)) := by
    intro a
    let wa : Fin d → ℂ := fun j => W j a
    have hwa_col : wa = W *ᵥ Pi.single a 1 := by ext j; simp [wa, mulVec]
    have hY_spec : W * Matrix.diagonal (fun b => ((μ b : ℝ) : ℂ)) * Wᴴ = Y :=
      spectral_decomp_eq hY_psd.1
    have hwa_norm : (vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) wa).re = 1 := by
      have haa := congrFun (congrFun hWhW a) a
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at haa
      unfold vecQuad
      simp only [one_mulVec, dotProduct, Pi.star_apply, wa]
      rw [haa, Complex.one_re]
    have hlhs : (vecQuad Y wa).re = μ a := by
      have hYwa : Y *ᵥ wa = ((μ a : ℝ) : ℂ) • wa := by
        calc Y *ᵥ wa
            = (W * Matrix.diagonal (fun b => ((μ b : ℝ) : ℂ)) * Wᴴ) *ᵥ (W *ᵥ Pi.single a 1) := by
              rw [← hwa_col, hY_spec]
          _ = W *ᵥ (Matrix.diagonal (fun b => ((μ b : ℝ) : ℂ)) *ᵥ ((Wᴴ * W) *ᵥ Pi.single a 1)) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = ((μ a : ℝ) : ℂ) • wa := by
              rw [hWhW, one_mulVec]
              have hd : Matrix.diagonal (fun b => ((μ b : ℝ) : ℂ)) *ᵥ Pi.single a 1 =
                  ((μ a : ℝ) : ℂ) • Pi.single a 1 := by
                ext b; by_cases hba : b = a
                · subst hba; simp [mulVec_single]
                · simp [mulVec_single, hba]
              rw [hd, mulVec_smul, ← hwa_col]
      unfold vecQuad
      rw [hYwa, dotProduct_smul, smul_eq_mul]
      have h1 : star wa ⬝ᵥ wa = vecQuad 1 wa := by simp [vecQuad]
      rw [h1]
      have him : (vecQuad 1 wa).im = 0 := vecQuad_im_zero_of_hermitian isHermitian_one wa
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hwa_norm, him]
      ring
    have hrhs : (vecQuad Y wa).re = ∑ i : Fin d, p a i * (lam i) ^ (1 / (m : ℝ)) := by
      have hY_conj : Y = Ktᴴ * Droot * Kt := by
        simp only [Y, hKtH.eq]
      have hvec : Kt *ᵥ wa = fun i => (Kt * W) i a := by
        ext i; simp [wa, mulVec, dotProduct, Matrix.mul_apply]
      have hq : vecQuad Y wa = vecQuad Droot (Kt *ᵥ wa) := by
        change vecQuad (Kt * Droot * Kt) wa = _
        have : Kt * Droot * Kt = Ktᴴ * Droot * (Ktᴴ)ᴴ := by
          rw [conjTranspose_conjTranspose, hKtH.eq]
        rw [this, vecQuad_conj, conjTranspose_conjTranspose]
      rw [hq, hvec]
      unfold vecQuad Droot
      simp only [mulVec_diagonal, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he : (starRingEnd ℂ) ((Kt * W) i a) *
          ((((lam i) ^ (1 / (m : ℝ)) : ℝ) : ℂ) * (Kt * W) i a) =
          ((((lam i) ^ (1 / (m : ℝ)) : ℝ) : ℂ) *
            ((Kt * W) i a * (starRingEnd ℂ) ((Kt * W) i a))) := by ring
      rw [he, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    rw [← hlhs, hrhs]
  -- Row sum `∑ i, p a i ≤ 1`:
  have hp_row : ∀ a : Fin d, ∑ i : Fin d, p a i ≤ 1 := by
    intro a
    let wa : Fin d → ℂ := fun j => W j a
    have hrow_eq : ∑ i : Fin d, p a i = (vecQuad Tt wa).re := by
      have hvec : Kt *ᵥ wa = fun i => (Kt * W) i a := by
        ext i; simp [wa, mulVec, dotProduct, Matrix.mul_apply]
      have h1 : (vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) (Kt *ᵥ wa)).re = ∑ i : Fin d, p a i := by
        rw [vecQuad_one_re]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hvec]
      rw [← h1]
      have hconj : vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) (Kt *ᵥ wa) =
          vecQuad (Ktᴴ * 1 * (Ktᴴ)ᴴ) wa := by
        rw [vecQuad_conj, conjTranspose_conjTranspose]
      rw [hconj, conjTranspose_conjTranspose, hKtH.eq, Matrix.mul_one, hKt2]
    rw [hrow_eq]
    have hTt_le : Tt ≼ₗ (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have hc := hT.2.conj Uᴴ
      simp only [Tt, Matrix.mul_one, conjTranspose_conjTranspose, hUhU] at hc ⊢
      exact hc
    have hsub := hTt_le.2 wa
    rw [vecQuad_sub, Complex.sub_re] at hsub
    have hwa1 : (vecQuad (1 : Matrix (Fin d) (Fin d) ℂ) wa).re = 1 := by
      have haa := congrFun (congrFun hWhW a) a
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at haa
      unfold vecQuad
      simp only [one_mulVec, dotProduct, Pi.star_apply, wa]
      rw [haa, Complex.one_re]
    linarith
  -- Column sum `∑ a, p a i = (Tt i i).re`:
  have hp_col : ∀ i : Fin d, ∑ a : Fin d, p a i = (Tt i i).re := by
    intro i
    have hprod : (Kt * W) * (Kt * W)ᴴ = Tt := by
      calc (Kt * W) * (Kt * W)ᴴ
          = Kt * (W * Wᴴ) * Ktᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Tt := by rw [hWW, Matrix.mul_one, hKtH.eq, hKt2]
    have hii := congrArg Complex.re (congrFun (congrFun hprod i) i)
    simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
      Complex.re_sum, Complex.ofReal_re] at hii
    exact hii
  -- Apply `sum_mul_pow_le` to each `a : Fin d`, then sum over `a`!
  have hpow_a : ∀ a : Fin d, (μ a) ^ m ≤ ∑ i : Fin d, p a i * lam i := by
    intro a
    rw [hμ_eq a]
    have hle := sum_mul_pow_le Finset.univ (p a) (fun i => (lam i) ^ (1 / (m : ℝ)))
      (fun i _ => hp_nn a i)
      (fun i _ => Real.rpow_nonneg (le_of_lt (hlam_pos i)) _) hm
    have hSp_le1 : (∑ i : Fin d, p a i) ^ (m - 1) ≤ 1 :=
      pow_le_one₀ (Finset.sum_nonneg fun i _ => hp_nn a i) (hp_row a)
    have hrpow_m : ∀ i : Fin d, ((lam i) ^ (1 / (m : ℝ))) ^ m = lam i := by
      intro i
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hlam_pos i)),
        one_div_mul_cancel (ne_of_gt hm_pos), Real.rpow_one]
    simp_rw [hrpow_m] at hle
    have hsum_nn : 0 ≤ ∑ i : Fin d, p a i * lam i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn a i) (le_of_lt (hlam_pos i))
    calc (∑ i : Fin d, p a i * (lam i) ^ (1 / (m : ℝ))) ^ m
        ≤ (∑ i : Fin d, p a i) ^ (m - 1) * (∑ i : Fin d, p a i * lam i) := hle
      _ ≤ 1 * (∑ i : Fin d, p a i * lam i) := mul_le_mul_of_nonneg_right hSp_le1 hsum_nn
      _ = ∑ i : Fin d, p a i * lam i := one_mul _
  have htr_ΓT : (Matrix.trace (Γ * T)).re = ∑ i : Fin d, (Tt i i).re * lam i := by
    have hΓ_spec : U * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ = Γ :=
      spectral_decomp_eq hΓ.1
    have hcyc : Matrix.trace (Γ * T) =
        Matrix.trace (Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Tt) := by
      rw [← hΓ_spec]
      calc Matrix.trace ((U * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ) * T)
          = Matrix.trace (U * (Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ * T)) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ * T) * U) :=
            Matrix.trace_mul_comm U _
        _ = Matrix.trace (Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Tt) := by
            simp only [Tt, Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  calc ∑ a : Fin d, (μ a) ^ m
      ≤ ∑ a : Fin d, ∑ i : Fin d, p a i * lam i := Finset.sum_le_sum fun a _ => hpow_a a
    _ = ∑ i : Fin d, (∑ a : Fin d, p a i) * lam i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ = (Matrix.trace (Γ * T)).re := by
        simp_rw [hp_col]; rw [htr_ΓT]

/-! ## 2. Tensor-Power Functional Calculus, Polar Similarity, & Trace Power Monotonicity -/

/-- `matTensor` distributes over `matCFC` on binary products? Wait: for `matPow`,
    `(A ⊗ₘ B)^p = A^p ⊗ₘ B^p` for all `A, B ≻ 0` and `p ∈ ℝ`! -/
lemma matPow_matTensor {d₁ d₂ : ℕ} {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hA : IsPD A) (hB : IsPD B) (p : ℝ) :
    matPow (isPD_matTensor hA hB).1 p = matPow hA.1 p ⊗ₘ matPow hB.1 p := by
  let UA : Matrix (Fin d₁) (Fin d₁) ℂ := hA.1.eigenvectorUnitary
  let UB : Matrix (Fin d₂) (Fin d₂) ℂ := hB.1.eigenvectorUnitary
  have hUA1 : UA * UAᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hA.1
  have hUA2 : UAᴴ * UA = 1 := conjTranspose_mul_eigenvectorUnitary hA.1
  have hUB1 : UB * UBᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hB.1
  have hUB2 : UBᴴ * UB = 1 := conjTranspose_mul_eigenvectorUnitary hB.1
  let U : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ := UA ⊗ₘ UB
  have hUUh : U * Uᴴ = 1 := by
    simp only [U, matTensor_conjTranspose, matTensor_mul, hUA1, hUB1, matTensor_one]
  have hUhU : Uᴴ * U = 1 := by
    simp only [U, matTensor_conjTranspose, matTensor_mul, hUA2, hUB2, matTensor_one]
  let ev : Fin (d₁ * d₂) → ℝ := fun idx =>
    hA.1.eigenvalues (finProdFinEquiv.symm idx).1 *
    hB.1.eigenvalues (finProdFinEquiv.symm idx).2
  have hten_diag : ∀ (fA : Fin d₁ → ℝ) (fB : Fin d₂ → ℝ),
      Matrix.diagonal (fun i => ((fA i : ℝ) : ℂ)) ⊗ₘ
        Matrix.diagonal (fun j => ((fB j : ℝ) : ℂ)) =
      Matrix.diagonal (fun idx =>
        (((fA (finProdFinEquiv.symm idx).1 * fB (finProdFinEquiv.symm idx).2 : ℝ)) : ℂ)) := by
    intro fA fB
    ext r s
    rw [matTensor_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · rw [Matrix.diagonal_apply_ne _ hrs]
      have hne : finProdFinEquiv.symm r ≠ finProdFinEquiv.symm s :=
        fun h => hrs (finProdFinEquiv.symm.injective h)
      by_cases h1 : (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm s).1
      · have h2 : (finProdFinEquiv.symm r).2 ≠ (finProdFinEquiv.symm s).2 :=
          fun h2 => hne (Prod.ext h1 h2)
        rw [Matrix.diagonal_apply_ne _ h2, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]
  have hAB_diag : A ⊗ₘ B = U * Matrix.diagonal (fun idx => ((ev idx : ℝ) : ℂ)) * Uᴴ := by
    calc A ⊗ₘ B
        = (UA * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * UAᴴ) ⊗ₘ
            (UB * Matrix.diagonal (fun j => ((hB.1.eigenvalues j : ℝ) : ℂ)) * UBᴴ) := by
          rw [spectral_decomp_eq hA.1, spectral_decomp_eq hB.1]
      _ = U * (Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) ⊗ₘ
            Matrix.diagonal (fun j => ((hB.1.eigenvalues j : ℝ) : ℂ))) * Uᴴ := by
          simp only [U, matTensor_conjTranspose, ← matTensor_mul]
      _ = U * Matrix.diagonal (fun idx => ((ev idx : ℝ) : ℂ)) * Uᴴ := by
          rw [hten_diag]
  rw [matPow, matCFC_eq_of_unitary_diag (isPD_matTensor hA hB).1 U hUUh hUhU ev hAB_diag]
  calc U * Matrix.diagonal (fun idx => (((ev idx) ^ p : ℝ) : ℂ)) * Uᴴ
      = U * (Matrix.diagonal (fun i => (((hA.1.eigenvalues i) ^ p : ℝ) : ℂ)) ⊗ₘ
          Matrix.diagonal (fun j => (((hB.1.eigenvalues j) ^ p : ℝ) : ℂ))) * Uᴴ := by
        rw [hten_diag]
        congr 2
        refine congrArg Matrix.diagonal (funext fun idx => ?_)
        norm_cast
        exact Real.mul_rpow (le_of_lt (hA.eigenvalues_pos _)) (le_of_lt (hB.eigenvalues_pos _))
    _ = matPow hA.1 p ⊗ₘ matPow hB.1 p := by
        simp only [U, UA, UB, matPow, matCFC, matTensor_conjTranspose, ← matTensor_mul]

/-- `(A^{⊗ n})^p = (A^p)^{⊗ n}` for all `A ≻ 0`, `n ∈ ℕ`, and `p ∈ ℝ`! -/
lemma matPow_matTensorPow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsPD A) (p : ℝ) :
    ∀ n : ℕ, matPow (isPD_matTensorPow hA n).1 p = matTensorPow (matPow hA.1 p) n
  | 0 => by
    change matPow (isPD_one 1).1 p = (1 : Matrix (Fin 1) (Fin 1) ℂ)
    rw [matPow, matCFC_eq_of_unitary_diag (isPD_one 1).1 1 (by simp) (by simp) (fun _ => 1)
      (by simp)]
    simp [Real.one_rpow]
  | n + 1 => by
    change matPow (isPD_matTensor (isPD_matTensorPow hA n) hA).1 p =
      matTensorPow (matPow hA.1 p) n ⊗ₘ matPow hA.1 p
    rw [matPow_matTensor (isPD_matTensorPow hA n) hA p, matPow_matTensorPow hA p n]

lemma matTensorPow_trace_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    ∀ n : ℕ, (Matrix.trace (matTensorPow A n)).re = ((Matrix.trace A).re) ^ n := by
  intro n
  have him : (Matrix.trace A).im = 0 := isHermitian_trace_im_zero hA
  have hreal : Matrix.trace A = (((Matrix.trace A).re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [him, Complex.ofReal_im])
  conv_lhs => rw [matTensorPow_trace, hreal, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Polar unitary similarity of `C * Cᴴ` and `Cᴴ * C` for an invertible square matrix `C`:
    `Tr((C * Cᴴ)^p) = Tr((Cᴴ * C)^p)` for ALL real exponents `p : ℝ`! -/
lemma trace_matPow_mul_conjTranspose_eq {d : ℕ}
    {C Cinv : Matrix (Fin d) (Fin d) ℂ} (hinv : Cinv * C = 1)
    (hA : IsPD (C * Cᴴ)) (hAt : IsPD (Cᴴ * C)) (p : ℝ) :
    Matrix.trace (matPow hA.1 p) = Matrix.trace (matPow hAt.1 p) := by
  let A := C * Cᴴ
  let Ah := matPow hA.1 (1 / 2)
  let Aih := matPow hA.1 (-(1 / 2))
  have hAihH : Aih.IsHermitian := isHermitian_matPow hA.1 _
  have hAih_A_Aih : Aih * A * Aih = 1 := by
    calc Aih * A * Aih
        = Aih * (Ah * Ah) * Aih := by rw [show Ah * Ah = A from matPow_half_sq hA]
      _ = (Aih * Ah) * (Ah * Aih) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [matPow_neg_mul_self hA (1 / 2), self_mul_matPow_neg hA (1 / 2), Matrix.mul_one]
  let W : Matrix (Fin d) (Fin d) ℂ := Aih * C
  have hWWh : W * Wᴴ = 1 := by
    simp only [W, conjTranspose_mul, hAihH.eq]
    calc (Aih * C) * (Cᴴ * Aih) = Aih * (C * Cᴴ) * Aih := by simp only [Matrix.mul_assoc]
      _ = 1 := hAih_A_Aih
  have hWhW : Wᴴ * W = 1 := by
    let L := Cinv * Ah
    have hLW : L * W = 1 := by
      calc (Cinv * Ah) * (Aih * C) = Cinv * (Ah * Aih) * C := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [self_mul_matPow_neg hA (1 / 2), Matrix.mul_one, hinv]
    have hL_eq_Wh : L = Wᴴ := by
      calc L = L * (W * Wᴴ) := by rw [hWWh, Matrix.mul_one]
        _ = (L * W) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = Wᴴ := by rw [hLW, Matrix.one_mul]
    rwa [← hL_eq_Wh]
  have hWhAW : Wᴴ * A * W = Cᴴ * C := by
    simp only [W, conjTranspose_mul, hAihH.eq]
    calc (Cᴴ * Aih) * A * (Aih * C) = Cᴴ * (Aih * A * Aih) * C := by simp only [Matrix.mul_assoc]
      _ = Cᴴ * C := by rw [hAih_A_Aih, Matrix.mul_one]
  let UA : Matrix (Fin d) (Fin d) ℂ := hA.1.eigenvectorUnitary
  let V : Matrix (Fin d) (Fin d) ℂ := Wᴴ * UA
  have hVVh : V * Vᴴ = 1 := by
    calc (Wᴴ * UA) * (Wᴴ * UA)ᴴ
        = Wᴴ * (UA * UAᴴ) * W := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [eigenvectorUnitary_mul_conjTranspose hA.1, Matrix.mul_one, hWhW]
  have hVhV : Vᴴ * V = 1 := by
    calc (Wᴴ * UA)ᴴ * (Wᴴ * UA)
        = UAᴴ * (W * Wᴴ) * UA := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hWWh, Matrix.mul_one, conjTranspose_mul_eigenvectorUnitary hA.1]
  have hAt_diag : Cᴴ * C = V * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
    rw [← hWhAW]
    calc Wᴴ * A * W
        = Wᴴ * (UA * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * UAᴴ) * W := by
          rw [spectral_decomp_eq hA.1]
      _ = V * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
          simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [matPow, matPow, matCFC_eq_of_unitary_diag hAt.1 V hVVh hVhV hA.1.eigenvalues hAt_diag]
  rw [matCFC_trace, Matrix.trace_mul_cycle, hVhV, Matrix.one_mul, Matrix.trace_diagonal]

/-- Trace monotonicity of `X ↦ Tr(X^p).re` for `p > 1` on positive-definite operators:
    `0 ≺ U ≼ₗ V ⟹ Tr(U^p).re ≤ Tr(V^p).re` (5-line consequence of `trace_mul_le_schatten`!). -/
lemma trace_matPow_mono_of_gt_one {d : ℕ} (hd : 0 < d)
    {U V : Matrix (Fin d) (Fin d) ℂ} (hU : IsPD U) (hV : IsPD V)
    (hUV : U ≼ₗ V) {p : ℝ} (hp : 1 < p) :
    (Matrix.trace (matPow hU.1 p)).re ≤ (Matrix.trace (matPow hV.1 p)).re := by
  let q : ℝ := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq : 1 < q := by
    unfold q; rw [one_lt_div hp1]; linarith
  have hpq : 1 / p + 1 / q = 1 := by
    unfold q; field_simp [ne_of_gt hp0, ne_of_gt hp1]; ring
  let W := matPow hU.1 (p - 1)
  have hW : IsPD W := isPD_matPow hU (p - 1)
  -- `Tr(U^p).re = Tr(U * U^{p-1}).re ≤ Tr(V * U^{p-1}).re`:
  have hUp_eq : matPow hU.1 p = U * W := by
    unfold W
    calc matPow hU.1 p = matPow hU.1 (1 + (p - 1)) := by congr 1; ring
      _ = matPow hU.1 1 * matPow hU.1 (p - 1) := (matPow_add hU 1 (p - 1)).symm
      _ = U * matPow hU.1 (p - 1) := by rw [matPow_one hU]
  have hdiff_nn : 0 ≤ (Matrix.trace ((V - U) * W)).re := by
    let Wh := matPow hU.1 ((p - 1) / 2)
    have hWhH : Wh.IsHermitian := isHermitian_matPow hU.1 _
    have hWh2 : Wh * Wh = W := by
      unfold Wh W
      rw [matPow_add hU]; congr 1; ring
    have hcyc : Matrix.trace ((V - U) * W) = Matrix.trace (Wh * (V - U) * Whᴴ) := by
      rw [hWhH.eq, ← hWh2]
      calc Matrix.trace ((V - U) * (Wh * Wh))
          = Matrix.trace (((V - U) * Wh) * Wh) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Wh * ((V - U) * Wh)) := Matrix.trace_mul_comm _ Wh
        _ = Matrix.trace (Wh * (V - U) * Wh) := by simp only [Matrix.mul_assoc]
    rw [hcyc]
    exact (IsPSD.conj hUV Wh).trace_re_nonneg
  have htr_le1 : (Matrix.trace (matPow hU.1 p)).re ≤ (Matrix.trace (V * W)).re := by
    rw [hUp_eq]
    have hsub : (V - U) * W = V * W - U * W := Matrix.sub_mul V U W
    rw [hsub, Matrix.trace_sub, Complex.sub_re] at hdiff_nn
    linarith
  have hsch := trace_mul_le_schatten hV.isPSD hW.isPSD hp hq hpq
  have hWq : matPow hW.1 q = matPow hU.1 p := by
    change matPow (isHermitian_matPow hU.1 (p - 1)) q = matPow hU.1 p
    rw [matPow_rpow hU]
    congr 1; unfold q; field_simp [ne_of_gt hp1]
  rw [hWq] at hsch
  have hcomb : (Matrix.trace (matPow hU.1 p)).re ≤
      ((Matrix.trace (matPow hV.1 p)).re) ^ (1 / p) *
      ((Matrix.trace (matPow hU.1 p)).re) ^ (1 / q) :=
    le_trans htr_le1 hsch
  have hSU_pos : 0 < (Matrix.trace (matPow hU.1 p)).re := (isPD_matPow hU p).trace_re_pos hd
  have hSV_pos : 0 < (Matrix.trace (matPow hV.1 p)).re := (isPD_matPow hV p).trace_re_pos hd
  have hfactor : (Matrix.trace (matPow hU.1 p)).re =
      ((Matrix.trace (matPow hU.1 p)).re) ^ (1 / p) *
      ((Matrix.trace (matPow hU.1 p)).re) ^ (1 / q) := by
    rw [← Real.rpow_add hSU_pos, hpq, Real.rpow_one]
  have hq_pos : 0 < ((Matrix.trace (matPow hU.1 p)).re) ^ (1 / q) :=
    Real.rpow_pos_of_pos hSU_pos _
  conv_lhs at hcomb => rw [hfactor]
  have hroot_le : ((Matrix.trace (matPow hU.1 p)).re) ^ (1 / p) ≤
      ((Matrix.trace (matPow hV.1 p)).re) ^ (1 / p) :=
    le_of_mul_le_mul_right hcomb hq_pos
  have hp_pow := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hSU_pos) _) hroot_le (le_of_lt hp0)
  rwa [← Real.rpow_mul (le_of_lt hSU_pos), ← Real.rpow_mul (le_of_lt hSV_pos),
    one_div_mul_cancel (ne_of_gt hp0), Real.rpow_one, Real.rpow_one] at hp_pow

/-! ## 3. Exact `2 × 2` Spectral Analysis of `M_cts^{-1/16384}` and `X₁` Enclosure -/

/-- Traceless Pauli vector part `V_cts = (1/80) X + (1/80) Z - (467/1900000) Y` of `H_cts`. -/
def V_cts : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 80 : ℂ)) • pauliX + ((1 / 80 : ℂ)) • pauliZ - ((467 / 1900000 : ℂ)) • pauliY

/-- Exact squared Bloch radius `r_sq = 1128343089 / 3610000000000` of `V_cts`. -/
def r_cts_sq : ℝ := (1128343089 : ℝ) / 3610000000000

/-- Exact `2 × 2` sandwich matrix `X₁ = ρ₁^{1/2} M_cts^{-1/16384} ρ₁^{1/2}`. -/
def X1_cts : Matrix (Fin 2) (Fin 2) ℂ :=
  matPow isPD_rho1Q.1 (1 / 2) *
  matPow isPD_M_cts.1 (-(1 / 16384 : ℝ)) *
  matPow isPD_rho1Q.1 (1 / 2)

lemma isPD_X1_cts : IsPD X1_cts :=
  isPD_conj_hermitian_inv (isHermitian_matPow isPD_rho1Q.1 (1 / 2))
    (matPow_neg_mul_self isPD_rho1Q (1 / 2))
    (isPD_matPow isPD_M_cts (-(1 / 16384 : ℝ)))

private lemma H_cts_eq_add_V_cts :
    H_cts = ((3798117 / 3800000 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + V_cts := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H_cts, V_cts, pauliX, pauliY, pauliZ, mat2]

private lemma isHermitian_V_cts : V_cts.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V_cts, pauliX, pauliY, pauliZ, mat2, conjTranspose_apply]; ring

private lemma trace_V_cts : Matrix.trace V_cts = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, V_cts, pauliX, pauliY, pauliZ, mat2]

private lemma V_cts_sq :
    V_cts * V_cts = ((r_cts_sq : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V_cts, r_cts_sq, pauliX, pauliY, pauliZ, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> norm_num

/-- Exact trace and determinant formulas for `X₁ = ρ₁^{1/2} M_cts^{-1/16384} ρ₁^{1/2}`
    in terms of the two eigenvalues `μ_± = 3798117 / 3800000 ± √r_cts_sq` of `H_cts`! -/
private lemma X1_cts_trace_and_det :
    let r : ℝ := Real.sqrt r_cts_sq
    let fp : ℝ := (((3798117 / 3800000 : ℝ) + r) / Real.sqrt 2) ^ (-(1 / 16384 : ℝ))
    let fm : ℝ := (((3798117 / 3800000 : ℝ) - r) / Real.sqrt 2) ^ (-(1 / 16384 : ℝ))
    (Matrix.trace X1_cts).re =
      ((fp + fm) / 2) - ((fm - fp) / (2 * r)) * (467 / 3800000 : ℝ) ∧
    (X1_cts.det).re = (3 / 16 : ℝ) * fp * fm := by
  intro r fp fm
  have hr_sq_pos : 0 < r_cts_sq := by unfold r_cts_sq; norm_num
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  let UV : Matrix (Fin 2) (Fin 2) ℂ := isHermitian_V_cts.eigenvectorUnitary
  have hUV1 : UV * UVᴴ = 1 := eigenvectorUnitary_mul_conjTranspose isHermitian_V_cts
  have hUV2 : UVᴴ * UV = 1 := conjTranspose_mul_eigenvectorUnitary isHermitian_V_cts
  let ev : Fin 2 → ℝ := isHermitian_V_cts.eigenvalues
  have hev_sum : ev 0 + ev 1 = 0 := by
    have htr := matCFC_trace isHermitian_V_cts (fun x => x)
    rw [matCFC_id, trace_V_cts] at htr
    have hre := congrArg Complex.re htr
    simpa [Fin.sum_univ_two, ev] using hre.symm
  have hev_sq : ∀ i : Fin 2, (ev i) ^ 2 = r_cts_sq := by
    intro i
    have hV2 := matCFC_mul isHermitian_V_cts (fun x => x) (fun x => x)
    rw [matCFC_id, V_cts_sq] at hV2
    -- Conjugate both sides of `((r_cts_sq : ℂ) • 1) = UV * diag(ev^2) * UVᴴ` by `UVᴴ ... UV`!
    have hconj : UVᴴ * (((r_cts_sq : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * UV =
        UVᴴ * (matCFC isHermitian_V_cts (fun x => x * x)) * UV := by rw [← hV2]
    have hlhs : UVᴴ * (((r_cts_sq : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * UV =
        ((r_cts_sq : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [hUV2]
    have hrhs : UVᴴ * (matCFC isHermitian_V_cts (fun x => x * x)) * UV =
        Matrix.diagonal (fun j => (((ev j * ev j : ℝ)) : ℂ)) := by
      unfold matCFC
      calc UVᴴ * (UV * Matrix.diagonal (fun j => (((ev j * ev j : ℝ)) : ℂ)) * UVᴴ) * UV
          = (UVᴴ * UV) * Matrix.diagonal (fun j => (((ev j * ev j : ℝ)) : ℂ)) * (UVᴴ * UV) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => (((ev j * ev j : ℝ)) : ℂ)) := by
            rw [hUV2, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs, hrhs] at hconj
    have hii := congrArg Complex.re (congrFun (congrFun hconj i) i)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.diagonal_apply_eq, Complex.ofReal_re] at hii
    linarith [hii]
  have hev_pm : ∀ i : Fin 2, ev i = r ∨ ev i = -r := by
    intro i
    have h1 : (ev i) ^ 2 = r ^ 2 := by
      rw [hev_sq i]; exact (Real.sq_sqrt (le_of_lt hr_sq_pos)).symm
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h1
  -- Diagonalize `M_cts = (1 / √2) H_cts` in the unitary eigenbasis `UV`!
  have hV_diag : V_cts = UV * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * UVᴴ :=
    (spectral_decomp_eq isHermitian_V_cts).symm
  let mev : Fin 2 → ℝ := fun i => ((3798117 / 3800000 : ℝ) + ev i) / Real.sqrt 2
  have hM_diag : M_cts = UV * Matrix.diagonal (fun i => ((mev i : ℝ) : ℂ)) * UVᴴ := by
    unfold M_cts
    rw [H_cts_eq_add_V_cts]
    have h1_diag : (1 : Matrix (Fin 2) (Fin 2) ℂ) = UV * (1 : Matrix (Fin 2) (Fin 2) ℂ) * UVᴴ := by
      rw [Matrix.mul_one, hUV1]
    conv_lhs => rw [h1_diag, hV_diag]
    have hlin : (((1 / Real.sqrt 2 : ℝ)) : ℂ) •
        (((3798117 / 3800000 : ℂ)) • (UV * 1 * UVᴴ) +
          UV * Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) * UVᴴ) =
        UV * ((((1 / Real.sqrt 2 : ℝ)) : ℂ) •
          (((3798117 / 3800000 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)))) * UVᴴ := by
      simp only [smul_add, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [hlin]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [mev, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast; ring
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  -- Evaluate `M_cts^{-1/16384}` via `matCFC_eq_of_unitary_diag` and 2-point linear interpolation!
  have hMpow_diag : matPow isPD_M_cts.1 (-(1 / 16384 : ℝ)) =
      UV * Matrix.diagonal (fun i => (((mev i) ^ (-(1 / 16384 : ℝ)) : ℝ) : ℂ)) * UVᴴ :=
    matCFC_eq_of_unitary_diag isPD_M_cts.1 UV hUV1 hUV2 mev hM_diag _
  have hinterp : ∀ i : Fin 2,
      (mev i) ^ (-(1 / 16384 : ℝ)) =
        ((fp + fm) / 2) - ((fm - fp) / (2 * r)) * ev i := by
    intro i
    rcases hev_pm i with hi | hi
    · simp only [mev, hi]
      change fp = ((fp + fm) / 2) - ((fm - fp) / (2 * r)) * r
      field_simp [hr_ne]; ring
    · simp only [mev, hi]
      have hsub_eq : (3798117 / 3800000 : ℝ) + -r = (3798117 / 3800000 : ℝ) - r := by ring
      rw [hsub_eq]
      change fm = ((fp + fm) / 2) - ((fm - fp) / (2 * r)) * (-r)
      field_simp [hr_ne]; ring
  have hMpow_lin : matPow isPD_M_cts.1 (-(1 / 16384 : ℝ)) =
      ((((fp + fm) / 2 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ((((fm - fp) / (2 * r) : ℝ)) : ℂ) • V_cts := by
    rw [hMpow_diag]
    have hdiag_split : Matrix.diagonal (fun i => (((mev i) ^ (-(1 / 16384 : ℝ)) : ℝ) : ℂ)) =
        ((((fp + fm) / 2 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((((fm - fp) / (2 * r) : ℝ)) : ℂ) • Matrix.diagonal (fun i => ((ev i : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [hinterp i, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.diagonal_apply_eq, smul_eq_mul]
        push_cast; ring
      · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
    rw [hdiag_split]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUV1, ← hV_diag]
  constructor
  · -- Trace of `X1_cts = ρ₁^{1/2} M_cts^{-1/16384} ρ₁^{1/2}` equals `Tr(ρ₁ * M_cts^{-1/16384})`!
    have htr_eq : Matrix.trace X1_cts =
        Matrix.trace (rho1Q * matPow isPD_M_cts.1 (-(1 / 16384 : ℝ))) := by
      unfold X1_cts
      rw [Matrix.trace_mul_cycle, matPow_half_sq isPD_rho1Q]
    rw [htr_eq, hMpow_lin, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_one,
      isFaithful_rho1Q.2]
    have htr_rho1_V : Matrix.trace (rho1Q * V_cts) = ((467 / 3800000 : ℝ) : ℂ) := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
        rho1Q, V_cts, pauliX, pauliY, pauliZ, mat2]
      ring_nf; simp only [Complex.I_sq]; norm_num
    rw [htr_rho1_V]
    simp only [smul_eq_mul, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.ofReal_re]
  · -- Determinant of `X1_cts`: `(X1_cts.det).re = det(ρ₁).re * det(M_cts^{-1/16384}).re = (3/16) * fp * fm`!
    have hdet_mul : X1_cts.det = rho1Q.det * (matPow isPD_M_cts.1 (-(1 / 16384 : ℝ))).det := by
      unfold X1_cts
      calc (matPow isPD_rho1Q.1 (1 / 2) * matPow isPD_M_cts.1 (-(1 / 16384 : ℝ)) *
              matPow isPD_rho1Q.1 (1 / 2)).det
          = (matPow isPD_rho1Q.1 (1 / 2)).det * (matPow isPD_M_cts.1 (-(1 / 16384 : ℝ))).det *
              (matPow isPD_rho1Q.1 (1 / 2)).det := by
            rw [Matrix.det_mul, Matrix.det_mul]
        _ = ((matPow isPD_rho1Q.1 (1 / 2)).det * (matPow isPD_rho1Q.1 (1 / 2)).det) *
              (matPow isPD_M_cts.1 (-(1 / 16384 : ℝ))).det := by ring
        _ = rho1Q.det * (matPow isPD_M_cts.1 (-(1 / 16384 : ℝ))).det := by
            rw [← Matrix.det_mul, matPow_half_sq isPD_rho1Q]
    have hdet_rho1 : rho1Q.det = ((3 / 16 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      simp [rho1Q, pauliY, mat2]
      ring_nf; simp only [Complex.I_sq]; norm_num
    have hev1_eq : ev 1 = -ev 0 := by linarith [hev_sum]
    have hdet_Mpow : (matPow isPD_M_cts.1 (-(1 / 16384 : ℝ))).det = (((fp * fm : ℝ)) : ℂ) := by
      rw [hMpow_diag]
      calc (UV * Matrix.diagonal (fun i => (((mev i) ^ (-(1 / 16384 : ℝ)) : ℝ) : ℂ)) * UVᴴ).det
          = (UVᴴ.det * UV.det) *
              (Matrix.diagonal (fun i => (((mev i) ^ (-(1 / 16384 : ℝ)) : ℝ) : ℂ))).det := by
            rw [Matrix.det_mul, Matrix.det_mul]; ring
        _ = (((mev 0) ^ (-(1 / 16384 : ℝ)) : ℝ) : ℂ) *
              (((mev 1) ^ (-(1 / 16384 : ℝ)) : ℝ) : ℂ) := by
            rw [← Matrix.det_mul, hUV2, Matrix.det_one, one_mul, Matrix.det_diagonal,
              Fin.prod_univ_two]
        _ = (((fp * fm : ℝ)) : ℂ) := by
            rcases hev_pm 0 with h0 | h0
            · have h1 : ev 1 = -r := by linarith
              have hm0 : mev 0 = ((3798117 / 3800000 : ℝ) + r) / Real.sqrt 2 := by simp [mev, h0]
              have hm1 : mev 1 = ((3798117 / 3800000 : ℝ) - r) / Real.sqrt 2 := by
                simp only [mev, h1]; ring
              rw [hm0, hm1]; push_cast; rfl
            · have h1 : ev 1 = r := by linarith
              have hm0 : mev 0 = ((3798117 / 3800000 : ℝ) - r) / Real.sqrt 2 := by
                simp only [mev, h0]; ring
              have hm1 : mev 1 = ((3798117 / 3800000 : ℝ) + r) / Real.sqrt 2 := by simp [mev, h1]
              rw [hm0, hm1]; push_cast; ring
    rw [hdet_mul, hdet_rho1, hdet_Mpow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring

/-- Cubic Taylor lower and upper enclosures for `Real.exp y` on `y ∈ [0, 1 / 10]`:
    `1 + y + (1 / 2) y² ≤ exp y ≤ 1 + y + (1 / 2) y² + (1 / 5) y³`. -/
private lemma exp_cubic_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ (1 : ℝ) / 10) :
    1 + y + (1 / 2 : ℝ) * y ^ 2 ≤ Real.exp y ∧
    Real.exp y ≤ 1 + y + (1 / 2 : ℝ) * y ^ 2 + (1 / 5 : ℝ) * y ^ 3 := by
  constructor
  · let g : ℝ → ℝ := fun x => Real.exp x - (1 + x + (1 / 2 : ℝ) * x ^ 2)
    let g' : ℝ → ℝ := fun x => Real.exp x - (1 + x)
    have hd : ∀ x ∈ Set.Icc 0 y, HasDerivAt g (g' x) x := by
      intro x _
      have hq : HasDerivAt (fun t : ℝ => 1 + t + (1 / 2 : ℝ) * t ^ 2) (1 + x) x := by
        have h1 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
        have hfn : ((fun _ : ℝ => (1 : ℝ)) + id + fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) =
            fun t : ℝ => 1 + t + (1 / 2 : ℝ) * t ^ 2 := by ext t; simp
        have hval : (0 : ℝ) + 1 + (1 / 2 : ℝ) * (↑(2 : ℕ) * x ^ (2 - 1)) = 1 + x := by
          push_cast; ring
        rwa [hfn, hval] at h1
      exact (Real.hasDerivAt_exp x).sub hq
    have hstep := le_of_hasDerivAt_nonneg hy0 hd (fun x _ => by
      unfold g'; linarith [Real.add_one_le_exp x])
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hstep; unfold g at hstep; linarith
  · let g : ℝ → ℝ := fun x => 1 + x + (1 / 2 : ℝ) * x ^ 2 + (1 / 5 : ℝ) * x ^ 3 - Real.exp x
    let g' : ℝ → ℝ := fun x => 1 + x + (3 / 5 : ℝ) * x ^ 2 - Real.exp x
    have hd : ∀ x ∈ Set.Icc 0 y, HasDerivAt g (g' x) x := by
      intro x _
      have hq : HasDerivAt (fun t : ℝ => 1 + t + (1 / 2 : ℝ) * t ^ 2 + (1 / 5 : ℝ) * t ^ 3)
          (1 + x + (3 / 5 : ℝ) * x ^ 2) x := by
        have h1 := (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))).add
          ((hasDerivAt_pow 3 x).const_mul (1 / 5 : ℝ))
        have hfn : ((fun _ : ℝ => (1 : ℝ)) + id + (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) +
            fun t : ℝ => (1 / 5 : ℝ) * t ^ 3) =
            fun t : ℝ => 1 + t + (1 / 2 : ℝ) * t ^ 2 + (1 / 5 : ℝ) * t ^ 3 := by ext t; simp
        have hval : (0 : ℝ) + 1 + (1 / 2 : ℝ) * (↑(2 : ℕ) * x ^ (2 - 1)) +
            (1 / 5 : ℝ) * (↑(3 : ℕ) * x ^ (3 - 1)) = 1 + x + (3 / 5 : ℝ) * x ^ 2 := by
          push_cast; ring
        rwa [hfn, hval] at h1
      exact hq.sub (Real.hasDerivAt_exp x)
    have hstep := le_of_hasDerivAt_nonneg hy0 hd (fun x hx => by
      have hx_abs : |x| ≤ (1 : ℝ) / 10 := by
        rw [abs_of_pos hx.1]; exact le_trans (le_of_lt hx.2) hy1
      unfold g'; linarith [exp_le_quad_three_fifths hx_abs])
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hstep; unfold g at hstep; linarith

/-- Two-variable convex majorization bound for `x ↦ x^p` (`p > 1`):
    if `λ₀, λ₁ > 0`, `λ₀ + λ₁ ≤ a_hi + b_hi`, `λ₀ * λ₁ ≥ D_lo`, `(a_hi + b_hi)^2 - 4 D_lo ≤ (b_hi - a_hi)^2`,
    `0 < a_hi ≤ b_hi`, and `a_hi^2 < D_lo`, then `λ₀^p + λ₁^p ≤ a_hi^p + b_hi^p`. -/
private lemma rpow_pair_le_of_sum_le_prod_ge {x₀ x₁ a_hi b_hi D_lo p : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁)
    (ha_pos : 0 < a_hi) (hab : a_hi ≤ b_hi)
    (hsum : x₀ + x₁ ≤ a_hi + b_hi)
    (hprod : D_lo ≤ x₀ * x₁)
    (hdisc : (a_hi + b_hi) ^ 2 - 4 * D_lo ≤ (b_hi - a_hi) ^ 2)
    (ha_sq : a_hi ^ 2 < D_lo)
    (hp : 1 < p) :
    x₀ ^ p + x₁ ^ p ≤ a_hi ^ p + b_hi ^ p := by
  let α := min x₀ x₁
  let β := max x₀ x₁
  have hα_pos : 0 < α := lt_min hx₀ hx₁
  have hβ_pos : 0 < β := lt_of_lt_of_le hα_pos (min_le_max)
  have hαβ_le : α ≤ β := min_le_max
  have hαβ_sum : α + β = x₀ + x₁ := min_add_max x₀ x₁
  have hαβ_prod : α * β = x₀ * x₁ := by
    rcases le_total x₀ x₁ with h | h
    · simp [α, β, min_eq_left h, max_eq_right h]
    · simp [α, β, min_eq_right h, max_eq_left h, mul_comm]
  have hαβ_rpow : x₀ ^ p + x₁ ^ p = α ^ p + β ^ p := by
    rcases le_total x₀ x₁ with h | h
    · simp [α, β, min_eq_left h, max_eq_right h]
    · simp [α, β, min_eq_right h, max_eq_left h, add_comm]
  rw [hαβ_rpow]
  -- Bound `β - α ≤ b_hi - a_hi` and hence `a_hi < β ≤ b_hi`:
  have hdiff_sq : (β - α) ^ 2 ≤ (b_hi - a_hi) ^ 2 := by
    have h1 : (β - α) ^ 2 = (α + β) ^ 2 - 4 * (α * β) := by ring
    have hsum_nn : 0 ≤ α + β := by linarith
    have hsum_hi_nn : 0 ≤ a_hi + b_hi := by linarith
    have hsum_sq : (α + β) ^ 2 ≤ (a_hi + b_hi) ^ 2 := by nlinarith
    linarith [hαβ_prod]
  have hdiff_le : β - α ≤ b_hi - a_hi := by
    have h1 : |β - α| ≤ |b_hi - a_hi| := sq_le_sq.mp hdiff_sq
    rwa [abs_of_nonneg (sub_nonneg.mpr hαβ_le), abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  have hβ_le_b : β ≤ b_hi := by linarith
  have ha_lt_β : a_hi < β := by
    have hβ2 : D_lo ≤ β ^ 2 := by nlinarith [hαβ_le, hα_pos, hprod, hαβ_prod]
    have hlt2 : a_hi ^ 2 < β ^ 2 := lt_of_lt_of_le ha_sq hβ2
    nlinarith [ha_pos, hβ_pos]
  -- Increase `α` to `αt = a_hi + b_hi - β ≥ α`, so `a_hi ≤ min αt β ≤ max αt β ≤ b_hi`:
  let αt := a_hi + b_hi - β
  have hα_le_αt : α ≤ αt := by linarith
  have hαt_ge_a : a_hi ≤ αt := by linarith
  have hαt_lt_b : αt < b_hi := by linarith
  have hα_rpow_le : α ^ p ≤ αt ^ p :=
    Real.rpow_le_rpow (le_of_lt hα_pos) hα_le_αt (by linarith)
  let u := min αt β
  let v := max αt β
  have hu_ge_a : a_hi ≤ u := le_min hαt_ge_a (le_of_lt ha_lt_β)
  have hv_le_b : v ≤ b_hi := max_le (le_of_lt hαt_lt_b) hβ_le_b
  have huv_le : u ≤ v := min_le_max
  have huv_sum : u + v = a_hi + b_hi := by
    have : min αt β + max αt β = αt + β := min_add_max αt β
    change min αt β + max αt β = _
    rw [this]; unfold αt; ring
  have huv_rpow : αt ^ p + β ^ p = u ^ p + v ^ p := by
    rcases le_total αt β with h | h
    · simp [u, v, min_eq_left h, max_eq_right h]
    · simp [u, v, min_eq_right h, max_eq_left h, add_comm]
  -- Use MVT on `f(t) = (t + (v - a_hi))^p - t^p` over `[a_hi, u] ⊂ (0, ∞)`!
  let c := v - a_hi
  have hc_nn : 0 ≤ c := by linarith
  let f : ℝ → ℝ := fun t => (t + c) ^ p - t ^ p
  let f' : ℝ → ℝ := fun t => p * (t + c) ^ (p - 1) - p * t ^ (p - 1)
  have hrpow_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun x : ℝ => x ^ p) (p * t ^ (p - 1)) t := by
    intro t ht
    have hcomp := (Real.hasDerivAt_exp (p * Real.log t)).comp t
      ((Real.hasDerivAt_log (ne_of_gt ht)).const_mul p)
    have hNear : (fun x : ℝ => Real.exp (p * Real.log x)) =ᶠ[𝓝 t] (fun x : ℝ => x ^ p) := by
      filter_upwards [lt_mem_nhds ht] with x hx
      rw [Real.rpow_def_of_pos hx, mul_comm]
    have hval : Real.exp (p * Real.log t) * (p * t⁻¹) = p * t ^ (p - 1) := by
      have hexp_eq : Real.exp (p * Real.log t) = t ^ p := by
        rw [Real.rpow_def_of_pos ht, mul_comm]
      have hsplit : t ^ p = t ^ (p - 1) * t := by
        calc t ^ p = t ^ ((p - 1) + 1) := by congr 1; ring
          _ = t ^ (p - 1) * t := by rw [Real.rpow_add ht, Real.rpow_one]
      rw [hexp_eq, hsplit]
      field_simp [ne_of_gt ht]
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq hNear.symm
  have hfd : ∀ t ∈ Set.Icc a_hi u, HasDerivAt f (f' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have htc_pos : 0 < t + c := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => (x + c) ^ p) (p * (t + c) ^ (p - 1)) t := by
      have hsh := (hasDerivAt_id t).add (hasDerivAt_const t c)
      have hc1 := (hrpow_deriv (t + c) htc_pos).comp t hsh
      have hfn : ((fun x : ℝ => x ^ p) ∘ ((id : ℝ → ℝ) + fun _ : ℝ => c)) =
          fun x : ℝ => (x + c) ^ p := by ext x; simp
      have hval : (p * (t + c) ^ (p - 1)) * ((1 : ℝ) + 0) = p * (t + c) ^ (p - 1) := by ring
      rwa [hfn, hval] at hc1
    exact hd1.sub (hrpow_deriv t ht_pos)
  have hf_mono := le_of_hasDerivAt_nonneg hu_ge_a hfd (fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos (le_of_lt ht.1)
    have hpow_le : t ^ (p - 1) ≤ (t + c) ^ (p - 1) :=
      Real.rpow_le_rpow (le_of_lt ht_pos) (by linarith) (by linarith)
    unfold f'
    nlinarith)
  have hfa : f a_hi = v ^ p - a_hi ^ p := by
    have hac : a_hi + c = v := by unfold c; ring
    unfold f; rw [hac]
  have hfu : f u = b_hi ^ p - u ^ p := by
    have huc : u + c = b_hi := by unfold c; linarith
    unfold f; rw [huc]
  rw [hfa, hfu] at hf_mono
  linarith

private def rad_cts : ℝ := Real.sqrt r_cts_sq
private def fp_cts : ℝ := (((3798117 / 3800000 : ℝ) + rad_cts) / Real.sqrt 2) ^ (-(1 / 16384 : ℝ))
private def fm_cts : ℝ := (((3798117 / 3800000 : ℝ) - rad_cts) / Real.sqrt 2) ^ (-(1 / 16384 : ℝ))

private lemma rad_cts_bounds :
    (176793781 / 10000000000 : ℝ) < rad_cts ∧ rad_cts < (88396891 / 5000000000 : ℝ) := by
  unfold rad_cts
  refine ⟨?_, ?_⟩
  · rw [show ((176793781 / 10000000000 : ℝ)) = Real.sqrt ((176793781 / 10000000000 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by unfold r_cts_sq; norm_num)
  · rw [show ((88396891 / 5000000000 : ℝ)) = Real.sqrt ((88396891 / 5000000000 : ℝ) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by unfold r_cts_sq; norm_num) (by unfold r_cts_sq; norm_num)

private lemma log2_and_log43_cts_bounds :
    ((34657359027 / 50000000000 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (69314718057 / 100000000000 : ℝ)) ∧
    (5753641449 / 20000000000 : ℝ) ≤ Real.log ((4 : ℝ) / 3) := by
  refine ⟨?_, ?_⟩
  · have hb := log_one_add_div_one_sub_bounds (z := (1 : ℝ) / 3) (by norm_num) (by norm_num) 10
    have hr2 : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
    rw [hr2] at hb
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · have hb := (log_one_add_div_one_sub_bounds (z := (1 : ℝ) / 7) (by norm_num) (by norm_num) 7).1
    have hr43 : (1 + (1 : ℝ) / 7) / (1 - (1 : ℝ) / 7) = (4 : ℝ) / 3 := by norm_num
    rw [hr43] at hb
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    linarith [hb]

private lemma fp_fm_cts_bounds :
    (5000100567329379 / 5000000000000000 : ℝ) ≤ fp_cts ∧
    fp_cts ≤ (500010056732943 / 500000000000000 : ℝ) ∧
    (5000111364670093 / 5000000000000000 : ℝ) ≤ fm_cts ∧
    fm_cts ≤ (100002227293403 / 100000000000000 : ℝ) := by
  have ⟨hrad_lo, hrad_hi⟩ := rad_cts_bounds
  have hl2_bounds := log2_and_log43_cts_bounds.1
  let μp : ℝ := (3798117 / 3800000 : ℝ) + rad_cts
  let μm : ℝ := (3798117 / 3800000 : ℝ) - rad_cts
  have hμp_lo : (193264931839 / 190000000000 : ℝ) < μp := by dsimp only [μp]; linarith only [hrad_lo]
  have hμp_hi : μp < (96632465929 / 95000000000 : ℝ) := by dsimp only [μp]; linarith only [hrad_hi]
  have hμm_lo : (93273384071 / 95000000000 : ℝ) < μm := by dsimp only [μm]; linarith only [hrad_hi]
  have hμm_hi : μm < (186546768161 / 190000000000 : ℝ) := by dsimp only [μm]; linarith only [hrad_lo]
  have hμp_pos : 0 < μp := lt_trans (by norm_num) hμp_lo
  have hμm_pos : 0 < μm := lt_trans (by norm_num) hμm_lo
  let Lp : ℝ := Real.log 2 - 2 * Real.log μp
  let Lm : ℝ := Real.log 2 - 2 * Real.log μm
  have hfp_exp : fp_cts = Real.exp ((1 / 32768 : ℝ) * Lp) := by
    have hpos : 0 < μp / Real.sqrt 2 := div_pos hμp_pos (Real.sqrt_pos.mpr (by norm_num))
    unfold fp_cts
    change (μp / Real.sqrt 2) ^ (-(1 / 16384 : ℝ)) = _
    rw [Real.rpow_def_of_pos hpos, Real.log_div (ne_of_gt hμp_pos) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
      Real.log_sqrt (by norm_num)]
    congr 1; dsimp only [Lp]; ring
  have hfm_exp : fm_cts = Real.exp ((1 / 32768 : ℝ) * Lm) := by
    have hpos : 0 < μm / Real.sqrt 2 := div_pos hμm_pos (Real.sqrt_pos.mpr (by norm_num))
    unfold fm_cts
    change (μm / Real.sqrt 2) ^ (-(1 / 16384 : ℝ)) = _
    rw [Real.rpow_def_of_pos hpos, Real.log_div (ne_of_gt hμm_pos) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
      Real.log_sqrt (by norm_num)]
    congr 1; dsimp only [Lm]; ring
  have hlog_μp_lo : (8518939629 / 500000000000 : ℝ) < Real.log μp := by
    have hb := (log_one_add_div_one_sub_bounds
      (z := (3264931839 / 383264931839 : ℝ)) (by norm_num) (by norm_num) 2).1
    have hrat : (1 + (3264931839 / 383264931839 : ℝ)) /
        (1 - (3264931839 / 383264931839 : ℝ)) = (193264931839 / 190000000000 : ℝ) := by norm_num
    rw [hrat] at hb
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hb' : (8518939629 / 500000000000 : ℝ) ≤ Real.log (193264931839 / 190000000000 : ℝ) := by
      linarith only [hb]
    exact lt_of_le_of_lt hb' (Real.log_lt_log (by norm_num) hμp_lo)
  have hlog_μp_hi : Real.log μp < (1064867461 / 62500000000 : ℝ) := by
    have hb := (log_one_add_div_one_sub_bounds
      (z := (1632465929 / 191632465929 : ℝ)) (by norm_num) (by norm_num) 2).2
    have hrat : (1 + (1632465929 / 191632465929 : ℝ)) /
        (1 - (1632465929 / 191632465929 : ℝ)) = (96632465929 / 95000000000 : ℝ) := by norm_num
    rw [hrat] at hb
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hb' : Real.log (96632465929 / 95000000000 : ℝ) ≤ (1064867461 / 62500000000 : ℝ) := by
      linarith only [hb]
    exact lt_of_lt_of_le (Real.log_lt_log hμp_pos hμp_hi) hb'
  have hnlog_μm_lo : (4585524217 / 250000000000 : ℝ) < -Real.log μm := by
    have hinv : (190000000000 / 186546768161 : ℝ) < 1 / μm := by
      rw [div_lt_div_iff₀ (by norm_num) hμm_pos]
      linarith only [hμm_hi]
    have hlog_inv : Real.log (1 / μm) = -Real.log μm := by rw [one_div, Real.log_inv]
    have hb := (log_one_add_div_one_sub_bounds
      (z := (3453231839 / 376546768161 : ℝ)) (by norm_num) (by norm_num) 2).1
    have hrat : (1 + (3453231839 / 376546768161 : ℝ)) /
        (1 - (3453231839 / 376546768161 : ℝ)) = (190000000000 / 186546768161 : ℝ) := by norm_num
    rw [hrat] at hb
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hb' : (4585524217 / 250000000000 : ℝ) ≤ Real.log (190000000000 / 186546768161 : ℝ) := by
      linarith only [hb]
    exact lt_of_le_of_lt hb' (hlog_inv ▸ Real.log_lt_log (by norm_num) hinv)
  have hnlog_μm_hi : -Real.log μm < (18342096997 / 1000000000000 : ℝ) := by
    have hinv : 1 / μm < (95000000000 / 93273384071 : ℝ) := by
      rw [div_lt_div_iff₀ hμm_pos (by norm_num)]
      linarith only [hμm_lo]
    have hlog_inv : Real.log (1 / μm) = -Real.log μm := by rw [one_div, Real.log_inv]
    have hb := (log_one_add_div_one_sub_bounds
      (z := (1726615929 / 188273384071 : ℝ)) (by norm_num) (by norm_num) 2).2
    have hrat : (1 + (1726615929 / 188273384071 : ℝ)) /
        (1 - (1726615929 / 188273384071 : ℝ)) = (95000000000 / 93273384071 : ℝ) := by norm_num
    rw [hrat] at hb
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have hb' : Real.log (95000000000 / 93273384071 : ℝ) ≤ (18342096997 / 1000000000000 : ℝ) := by
      linarith only [hb]
    exact lt_of_lt_of_le (hlog_inv ▸ Real.log_lt_log (one_div_pos.mpr hμm_pos) hinv) hb'
  have hLp_lo : (32953571089 / 50000000000 : ℝ) ≤ Lp := by
    dsimp only [Lp]; linarith only [hl2_bounds.1, hlog_μp_hi]
  have hLp_hi : Lp ≤ (32953571103 / 50000000000 : ℝ) := by
    dsimp only [Lp]; linarith only [hl2_bounds.2, hlog_μp_lo]
  have hLm_lo : (72983137427 / 100000000000 : ℝ) ≤ Lm := by
    dsimp only [Lm]; linarith only [hl2_bounds.1, hnlog_μm_lo]
  have hLm_hi : Lm ≤ (72983137457 / 100000000000 : ℝ) := by
    dsimp only [Lm]; linarith only [hl2_bounds.2, hnlog_μm_hi]
  let yp_lo : ℝ := (1 / 32768 : ℝ) * (32953571089 / 50000000000 : ℝ)
  let yp_hi : ℝ := (1 / 32768 : ℝ) * (32953571103 / 50000000000 : ℝ)
  let ym_lo : ℝ := (1 / 32768 : ℝ) * (72983137427 / 100000000000 : ℝ)
  let ym_hi : ℝ := (1 / 32768 : ℝ) * (72983137457 / 100000000000 : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfp_exp]
    have hy0 : 0 ≤ yp_lo := by dsimp only [yp_lo]; norm_num
    have hy1 : yp_lo ≤ (1 : ℝ) / 10 := by dsimp only [yp_lo]; norm_num
    have hc : (5000100567329379 / 5000000000000000 : ℝ) ≤ 1 + yp_lo + (1 / 2 : ℝ) * yp_lo ^ 2 := by
      dsimp only [yp_lo]; norm_num
    exact le_trans hc (le_trans (exp_cubic_bounds hy0 hy1).1
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLp_lo (by norm_num))))
  · rw [hfp_exp]
    have hy0 : 0 ≤ yp_hi := by dsimp only [yp_hi]; norm_num
    have hy1 : yp_hi ≤ (1 : ℝ) / 10 := by dsimp only [yp_hi]; norm_num
    have hc : 1 + yp_hi + (1 / 2 : ℝ) * yp_hi ^ 2 + (1 / 5 : ℝ) * yp_hi ^ 3 ≤
        (500010056732943 / 500000000000000 : ℝ) := by
      dsimp only [yp_hi]; norm_num
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLp_hi (by norm_num)))
      (le_trans (exp_cubic_bounds hy0 hy1).2 hc)
  · rw [hfm_exp]
    have hy0 : 0 ≤ ym_lo := by dsimp only [ym_lo]; norm_num
    have hy1 : ym_lo ≤ (1 : ℝ) / 10 := by dsimp only [ym_lo]; norm_num
    have hc : (5000111364670093 / 5000000000000000 : ℝ) ≤ 1 + ym_lo + (1 / 2 : ℝ) * ym_lo ^ 2 := by
      dsimp only [ym_lo]; norm_num
    exact le_trans hc (le_trans (exp_cubic_bounds hy0 hy1).1
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLm_lo (by norm_num))))
  · rw [hfm_exp]
    have hy0 : 0 ≤ ym_hi := by dsimp only [ym_hi]; norm_num
    have hy1 : ym_hi ≤ (1 : ℝ) / 10 := by dsimp only [ym_hi]; norm_num
    have hc : 1 + ym_hi + (1 / 2 : ℝ) * ym_hi ^ 2 + (1 / 5 : ℝ) * ym_hi ^ 3 ≤
        (100002227293403 / 100000000000000 : ℝ) := by
      dsimp only [ym_hi]; norm_num
    exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLm_hi (by norm_num)))
      (le_trans (exp_cubic_bounds hy0 hy1).2 hc)

private lemma X1_cts_trace_det_rational_bounds :
    (Matrix.trace X1_cts).re ≤ (10000211857 / 10000000000 : ℝ) ∧
    (18750794753 / 100000000000 : ℝ) ≤ (X1_cts.det).re := by
  have ⟨htr_X1, hdet_X1⟩ := X1_cts_trace_and_det
  change (Matrix.trace X1_cts).re =
      ((fp_cts + fm_cts) / 2) - ((fm_cts - fp_cts) / (2 * rad_cts)) * (467 / 3800000 : ℝ) at htr_X1
  change (X1_cts.det).re = (3 / 16 : ℝ) * fp_cts * fm_cts at hdet_X1
  have ⟨hrad_lo, hrad_hi⟩ := rad_cts_bounds
  have ⟨hfp_lo, hfp_hi, hfm_lo, hfm_hi⟩ := fp_fm_cts_bounds
  refine ⟨?_, ?_⟩
  · rw [htr_X1]
    have h2rad_pos : 0 < 2 * rad_cts := by linarith only [hrad_lo]
    have h2rad_le : 2 * rad_cts ≤ 2 * (88396891 / 5000000000 : ℝ) := by linarith only [hrad_hi]
    have hquot_ge :
        ((5000111364670093 / 5000000000000000 : ℝ) - (500010056732943 / 500000000000000 : ℝ)) /
          (2 * (88396891 / 5000000000 : ℝ)) ≤
        (fm_cts - fp_cts) / (2 * rad_cts) := by
      have h1 :
          ((5000111364670093 / 5000000000000000 : ℝ) - (500010056732943 / 500000000000000 : ℝ)) /
            (2 * (88396891 / 5000000000 : ℝ)) ≤
          ((5000111364670093 / 5000000000000000 : ℝ) - (500010056732943 / 500000000000000 : ℝ)) /
            (2 * rad_cts) :=
        div_le_div_of_nonneg_left (by norm_num) h2rad_pos h2rad_le
      have h2 :
          ((5000111364670093 / 5000000000000000 : ℝ) - (500010056732943 / 500000000000000 : ℝ)) /
            (2 * rad_cts) ≤
          (fm_cts - fp_cts) / (2 * rad_cts) :=
        div_le_div_of_nonneg_right (by linarith only [hfm_lo, hfp_hi]) (le_of_lt h2rad_pos)
      exact le_trans h1 h2
    have hrat_T :
        (((500010056732943 / 500000000000000 : ℝ) + (100002227293403 / 100000000000000 : ℝ)) / 2) -
        (((5000111364670093 / 5000000000000000 : ℝ) - (500010056732943 / 500000000000000 : ℝ)) /
          (2 * (88396891 / 5000000000 : ℝ))) * (467 / 3800000 : ℝ) ≤
        (10000211857 / 10000000000 : ℝ) := by norm_num
    linarith only [hfp_hi, hfm_hi, hquot_ge, hrat_T]
  · rw [hdet_X1]
    have hprod_ge :
        (5000100567329379 / 5000000000000000 : ℝ) * (5000111364670093 / 5000000000000000 : ℝ) ≤
        fp_cts * fm_cts :=
      mul_le_mul hfp_lo hfm_lo (by norm_num) (le_trans (by norm_num) hfp_lo)
    have hrat_D : (18750794753 / 100000000000 : ℝ) ≤ (3 / 16 : ℝ) *
        ((5000100567329379 / 5000000000000000 : ℝ) * (5000111364670093 / 5000000000000000 : ℝ)) := by
      norm_num
    have hmul : (3 / 16 : ℝ) *
        ((5000100567329379 / 5000000000000000 : ℝ) * (5000111364670093 / 5000000000000000 : ℝ)) ≤
        (3 / 16 : ℝ) * fp_cts * fm_cts := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
    exact le_trans hrat_D hmul

/-- **Core `2 × 2` Numerical Certificate Lemma**:
    For every `r ∈ [132014 / 1000000, 132023 / 1000000]`, with `h = 1 / 32768` and
    `p' = 32768 / 32767 = 1 / (1 - h)`,
    `(1 - h) * log(Tr(X₁^{p'}).re) - h * r ≤ -353 / 538667955000`! -/
private lemma X1_cts_log_schatten_bound {r : ℝ} (hr : InExponentInterval r) :
    (32767 / 32768 : ℝ) *
      Real.log ((Matrix.trace (matPow isPD_X1_cts.1 (32768 / 32767 : ℝ))).re) -
    (1 / 32768 : ℝ) * r ≤
    -(353 / 538667955000 : ℝ) := by
  have ⟨htr_le_Thi, hdet_ge_Dlo⟩ := X1_cts_trace_det_rational_bounds
  have ⟨hl2_bounds, hl43_lo⟩ := log2_and_log43_cts_bounds
  let evX : Fin 2 → ℝ := isPD_X1_cts.1.eigenvalues
  have hevX0 : 0 < evX 0 := isPD_X1_cts.eigenvalues_pos 0
  have hevX1 : 0 < evX 1 := isPD_X1_cts.eigenvalues_pos 1
  have hevX_sum : evX 0 + evX 1 = (Matrix.trace X1_cts).re := by
    have h := matCFC_trace isPD_X1_cts.1 (fun x => x)
    rw [matCFC_id] at h
    have hre := congrArg Complex.re h
    rw [Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre.symm
  have hevX_prod : evX 0 * evX 1 = (X1_cts.det).re := by
    have h := det_eq_prod_eigenvalues_complex isPD_X1_cts.1
    have hre := congrArg Complex.re h
    rw [Fin.prod_univ_two, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    exact hre.symm
  let a_hi : ℝ := (6250132551 / 25000000000 : ℝ)
  let b_hi : ℝ := (37500794183 / 50000000000 : ℝ)
  have hab_sum : a_hi + b_hi = (10000211857 / 10000000000 : ℝ) := by
    dsimp only [a_hi, b_hi]; norm_num
  have hmaj := rpow_pair_le_of_sum_le_prod_ge hevX0 hevX1
    (a_hi := a_hi) (b_hi := b_hi) (D_lo := (18750794753 / 100000000000 : ℝ))
    (p := (32768 / 32767 : ℝ))
    (by dsimp only [a_hi]; norm_num)
    (by dsimp only [a_hi, b_hi]; norm_num)
    (by rw [hevX_sum, hab_sum]; exact htr_le_Thi)
    (by rw [hevX_prod]; exact hdet_ge_Dlo)
    (by dsimp only [a_hi, b_hi]; norm_num)
    (by dsimp only [a_hi]; norm_num)
    (by norm_num)
  have htr_Xp_eq : (Matrix.trace (matPow isPD_X1_cts.1 (32768 / 32767 : ℝ))).re =
      (evX 0) ^ (32768 / 32767 : ℝ) + (evX 1) ^ (32768 / 32767 : ℝ) := by
    rw [matPow, matCFC_trace, Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  let v : ℝ := (1 / 32767 : ℝ)
  let ya_hi : ℝ := v * ((4 * a_hi - 1) - 2 * (34657359027 / 50000000000 : ℝ))
  let yb_hi : ℝ := v * (((4 / 3 : ℝ) * b_hi - 1) - (5753641449 / 20000000000 : ℝ))
  have ha_pow_le : a_hi ^ (32768 / 32767 : ℝ) ≤ (249994725336587 / 1000000000000000 : ℝ) := by
    have ha_pos : 0 < a_hi := by dsimp only [a_hi]; norm_num
    have hsplit : a_hi ^ (32768 / 32767 : ℝ) = a_hi * Real.exp (v * Real.log a_hi) := by
      have hp : (32768 / 32767 : ℝ) = 1 + v := by dsimp only [v]; norm_num
      rw [hp, Real.rpow_add ha_pos, Real.rpow_one, Real.rpow_def_of_pos ha_pos, mul_comm (Real.log a_hi) v]
    have hlog_a : Real.log a_hi ≤ (4 * a_hi - 1) - 2 * (34657359027 / 50000000000 : ℝ) := by
      have h4 : Real.log (4 * a_hi) = Real.log 4 + Real.log a_hi :=
        Real.log_mul (by norm_num) (ne_of_gt ha_pos)
      have hl4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hle1 : Real.log (4 * a_hi) ≤ 4 * a_hi - 1 :=
        Real.log_le_sub_one_of_pos (mul_pos (by norm_num) ha_pos)
      rw [h4, hl4] at hle1
      have h2l2 : 2 * (34657359027 / 50000000000 : ℝ) ≤ 2 * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2_bounds.1 (by norm_num)
      exact le_sub_iff_add_le'.mpr (le_trans (add_le_add h2l2 le_rfl) hle1)
    have hexp1 : Real.exp (v * Real.log a_hi) ≤ Real.exp ya_hi :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_a (by dsimp only [v]; norm_num))
    have hexp2 : Real.exp ya_hi ≤ 1 + ya_hi + (3 / 5 : ℝ) * ya_hi ^ 2 :=
      exp_le_quad_three_fifths (by dsimp only [ya_hi, v, a_hi]; rw [abs_le]; constructor <;> norm_num)
    have hc : a_hi * (1 + ya_hi + (3 / 5 : ℝ) * ya_hi ^ 2) ≤
        (249994725336587 / 1000000000000000 : ℝ) := by
      dsimp only [ya_hi, v, a_hi]; norm_num
    rw [hsplit]
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hexp1 hexp2) (le_of_lt ha_pos)) hc
  have hb_pow_le : b_hi ^ (32768 / 32767 : ℝ) ≤ (375004649659473 / 500000000000000 : ℝ) := by
    have hb_pos : 0 < b_hi := by dsimp only [b_hi]; norm_num
    have hsplit : b_hi ^ (32768 / 32767 : ℝ) = b_hi * Real.exp (v * Real.log b_hi) := by
      have hp : (32768 / 32767 : ℝ) = 1 + v := by dsimp only [v]; norm_num
      rw [hp, Real.rpow_add hb_pos, Real.rpow_one, Real.rpow_def_of_pos hb_pos, mul_comm (Real.log b_hi) v]
    have hlog_b : Real.log b_hi ≤ ((4 / 3 : ℝ) * b_hi - 1) - (5753641449 / 20000000000 : ℝ) := by
      have h43 : Real.log ((4 / 3 : ℝ) * b_hi) = Real.log ((4 : ℝ) / 3) + Real.log b_hi :=
        Real.log_mul (by norm_num) (ne_of_gt hb_pos)
      have hle1 : Real.log ((4 / 3 : ℝ) * b_hi) ≤ (4 / 3 : ℝ) * b_hi - 1 :=
        Real.log_le_sub_one_of_pos (mul_pos (by norm_num) hb_pos)
      linarith only [h43, hle1, hl43_lo]
    have hexp1 : Real.exp (v * Real.log b_hi) ≤ Real.exp yb_hi :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_b (by dsimp only [v]; norm_num))
    have hexp2 : Real.exp yb_hi ≤ 1 + yb_hi + (3 / 5 : ℝ) * yb_hi ^ 2 :=
      exp_le_quad_three_fifths (by dsimp only [yb_hi, v, b_hi]; rw [abs_le]; constructor <;> norm_num)
    have hc : b_hi * (1 + yb_hi + (3 / 5 : ℝ) * yb_hi ^ 2) ≤
        (375004649659473 / 500000000000000 : ℝ) := by
      dsimp only [yb_hi, v, b_hi]; norm_num
    rw [hsplit]
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hexp1 hexp2) (le_of_lt hb_pos)) hc
  have htr_Xp_pos : 0 < (Matrix.trace (matPow isPD_X1_cts.1 (32768 / 32767 : ℝ))).re :=
    (isPD_matPow isPD_X1_cts (32768 / 32767 : ℝ)).trace_re_pos Nat.zero_lt_two
  have htr_Xp_le :
      (Matrix.trace (matPow isPD_X1_cts.1 (32768 / 32767 : ℝ))).re ≤
      (249994725336587 / 1000000000000000 : ℝ) + (375004649659473 / 500000000000000 : ℝ) := by
    rw [htr_Xp_eq]
    exact le_trans hmaj (add_le_add ha_pow_le hb_pow_le)
  have hlog_tr_le :
      Real.log ((Matrix.trace (matPow isPD_X1_cts.1 (32768 / 32767 : ℝ))).re) ≤
      ((249994725336587 / 1000000000000000 : ℝ) + (375004649659473 / 500000000000000 : ℝ)) - 1 :=
    le_trans (Real.log_le_sub_one_of_pos htr_Xp_pos) (sub_le_sub_right htr_Xp_le 1)
  have hterm1 :
      (32767 / 32768 : ℝ) *
        Real.log ((Matrix.trace (matPow isPD_X1_cts.1 (32768 / 32767 : ℝ))).re) ≤
      (32767 / 32768 : ℝ) *
        (((249994725336587 / 1000000000000000 : ℝ) + (375004649659473 / 500000000000000 : ℝ)) - 1) :=
    mul_le_mul_of_nonneg_left hlog_tr_le (by norm_num)
  have hterm2 : (1 / 32768 : ℝ) * (132014 / 1000000 : ℝ) ≤ (1 / 32768 : ℝ) * r :=
    mul_le_mul_of_nonneg_left hr.1 (by norm_num)
  have hfinal_rat :
      (32767 / 32768 : ℝ) *
        (((249994725336587 / 1000000000000000 : ℝ) + (375004649659473 / 500000000000000 : ℝ)) - 1) -
      (1 / 32768 : ℝ) * (132014 / 1000000 : ℝ) ≤
      -(353 / 538667955000 : ℝ) := by norm_num
  exact le_trans (sub_le_sub hterm1 hterm2) hfinal_rat

/-! ## 4. Finite-`n` Exponential Decay & Composite Error Exponents -/

/-- Worst-case composite Type-II error `β_n(T) = max(Tr(P_alt^{⊗ n} T).re, Tr(Q_alt^{⊗ n} T).re)`. -/
def compTypeIIError (n : ℕ) (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  max ((Matrix.trace (matTensorPow P_alt n * T)).re)
      ((Matrix.trace (matTensorPow Q_alt n * T)).re)

/-- Worst-case composite null acceptance (success) probability
    `min(Tr(ρ₁^{⊗ n} T).re, Tr(ρ₂^{⊗ n} T).re)`. -/
def compNullSuccess (n : ℕ) (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  min ((Matrix.trace (matTensorPow rho1Q n * T)).re)
      ((Matrix.trace (matTensorPow rho2Q n * T)).re)

/-- Worst-case composite Type-I error
    `α_n(T) = max(Tr(ρ₁^{⊗ n}(I - T)).re, Tr(ρ₂^{⊗ n}(I - T)).re)`. -/
def compTypeIError (n : ℕ) (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  max ((Matrix.trace (matTensorPow rho1Q n * (1 - T))).re)
      ((Matrix.trace (matTensorPow rho2Q n * (1 - T))).re)

/-- Optimal `n`-copy composite Type-I error under Type-II exponent `β_n(T) ≤ exp(-n r)`. -/
def optCompTypeIError (n : ℕ) (r : ℝ) : ℝ :=
  sInf {α : ℝ | ∃ T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    IsEffect T ∧ compTypeIIError n T ≤ Real.exp (-(n : ℝ) * r) ∧ α = compTypeIError n T}

/-- Optimal `n`-copy composite null success probability under Type-II exponent `β_n(T) ≤ exp(-n r)`. -/
def optCompNullSuccess (n : ℕ) (r : ℝ) : ℝ :=
  sSup {s : ℝ | ∃ T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
    IsEffect T ∧ compTypeIIError n T ≤ Real.exp (-(n : ℝ) * r) ∧ s = compNullSuccess n T}

lemma trace_density_tensorPow_one {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsFaithfulState ρ) (n : ℕ) :
    Matrix.trace (matTensorPow ρ n) = 1 := by
  rw [matTensorPow_trace, hρ.2, one_pow]

lemma effect_trace_bounds {d : ℕ} {ρ T : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsPSD ρ) (hT : IsEffect T) :
    0 ≤ (Matrix.trace (ρ * T)).re ∧ (Matrix.trace (ρ * T)).re ≤ (Matrix.trace ρ).re := by
  let S := matCFC hρ.1 Real.sqrt
  have hSH : S.IsHermitian := isHermitian_matCFC hρ.1 Real.sqrt
  have hS2 : S * S = ρ := by
    rw [matCFC_mul]
    have hcongr : matCFC hρ.1 (fun x => Real.sqrt x * Real.sqrt x) =
        matCFC hρ.1 (fun x => x) := by
      unfold matCFC; congr 2
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      norm_cast; exact Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)
    rw [hcongr, matCFC_id]
  have hcyc : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      Matrix.trace (ρ * A) = Matrix.trace (S * A * Sᴴ) := by
    intro A
    rw [hSH.eq, ← hS2]
    calc Matrix.trace ((S * S) * A)
        = Matrix.trace (S * (S * A)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S * A) * S) := Matrix.trace_mul_comm S _
      _ = Matrix.trace (S * A * S) := by simp only [Matrix.mul_assoc]
  constructor
  · rw [hcyc T]
    exact (hT.1.conj S).trace_re_nonneg
  · have hle := (hT.2.conj S).trace_re_le
    rw [← hcyc T, ← hcyc 1, Matrix.mul_one] at hle
    exact hle

lemma compTypeIError_eq_one_sub_compNullSuccess (n : ℕ)
    (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    compTypeIError n T = 1 - compNullSuccess n T := by
  have h1 : (Matrix.trace (matTensorPow rho1Q n * (1 - T))).re =
      1 - (Matrix.trace (matTensorPow rho1Q n * T)).re := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      trace_density_tensorPow_one isFaithful_rho1Q n, Complex.sub_re, Complex.one_re]
  have h2 : (Matrix.trace (matTensorPow rho2Q n * (1 - T))).re =
      1 - (Matrix.trace (matTensorPow rho2Q n * T)).re := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      trace_density_tensorPow_one isFaithful_rho2Q n, Complex.sub_re, Complex.one_re]
  unfold compTypeIError compNullSuccess
  rw [h1, h2]
  rcases le_total ((Matrix.trace (matTensorPow rho1Q n * T)).re)
      ((Matrix.trace (matTensorPow rho2Q n * T)).re) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]

/-- **Finite-`n` Matrix-Level True Composite Hypothesis Testing Exponential Decay Theorem**:
    For EVERY `r ∈ [132014 / 1000000, 132023 / 1000000]`, EVERY block length `n ≥ 1`, and EVERY
    measurement effect `0 ≼ₗ T_n ≼ₗ I` on `(ℂ²)^{⊗ n}`, whenever
    `max(Tr(P_alt^{⊗ n} T_n).re, Tr(Q_alt^{⊗ n} T_n).re) ≤ exp(-n r)`, we have unconditionally:
    `Tr(ρ₁^{⊗ n} T_n).re ≤ 2^{1 / 30001} * exp(-353 * n / 538667955000)`. -/
theorem true_composite_testing_exp_decay {r : ℝ} (hr : InExponentInterval r)
    {n : ℕ} (_hn : 1 ≤ n) {T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hT : IsEffect T)
    (hβ : compTypeIIError n T ≤ Real.exp (-(n : ℝ) * r)) :
    (Matrix.trace (matTensorPow rho1Q n * T)).re ≤
      (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000)) := by
  have hd_pos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
  let hΓ := isPD_altSum n
  let hρn := isPD_matTensorPow isPD_rho1Q n
  let hMn := isPD_matTensorPow isPD_M_cts n
  -- Dyadic exponents: `m = 32768 = 2^15`, `h = 1 / 32768`, `p' = 32768 / 32767`, `q' = 32768`!
  let m : ℕ := 32768
  have hm1 : 1 ≤ m := by decide
  let h : ℝ := (1 / 32768 : ℝ)
  let pExp : ℝ := (32768 / 32767 : ℝ)
  let qExp : ℝ := (32768 : ℝ)
  -- Step 1: Factor `Tr(ρ₁^{⊗ n} T)` as `Tr(An * Bn)` with `An ≻ 0` and `Bn ≽ 0`:
  let Δ := matPow hΓ.1 (1 / (2 * (m : ℝ)))
  let Δinv := matPow hΓ.1 (-(1 / (2 * (m : ℝ))))
  have hΔH : Δ.IsHermitian := isHermitian_matPow hΓ.1 _
  have hΔinvH : Δinv.IsHermitian := isHermitian_matPow hΓ.1 _
  let Rn := matPow hρn.1 (1 / 2)
  let Rn_inv := matPow hρn.1 (-(1 / 2))
  have hRnH : Rn.IsHermitian := isHermitian_matPow hρn.1 _
  let C := Δinv * Rn
  let Cinv := Rn_inv * Δ
  have hC_inv : Cinv * C = 1 := by
    calc (Rn_inv * Δ) * (Δinv * Rn)
        = Rn_inv * (Δ * Δinv) * Rn := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [self_mul_matPow_neg hΓ (1 / (2 * (m : ℝ))), Matrix.mul_one,
            matPow_neg_mul_self hρn (1 / 2)]
  let An := C * Cᴴ
  let Bn := Δ * T * Δ
  have hAn_eq : An = Δinv * matTensorPow rho1Q n * Δinv := by
    simp only [An, C, conjTranspose_mul, hΔinvH.eq, hRnH.eq]
    calc (Δinv * Rn) * (Rn * Δinv) = Δinv * (Rn * Rn) * Δinv := by simp only [Matrix.mul_assoc]
      _ = Δinv * matTensorPow rho1Q n * Δinv := by
          rw [show Rn * Rn = matTensorPow rho1Q n from matPow_half_sq hρn]
  have hAn_pd : IsPD An := by
    rw [hAn_eq]
    exact isPD_conj_hermitian_inv hΔinvH (matPow_neg_mul_self hΓ _) hρn
  have hBn_psd : IsPSD Bn := by
    have : Bn = Δ * T * Δᴴ := by simp only [Bn, hΔH.eq]
    rw [this]; exact hT.1.conj Δ
  have htr_prod : Matrix.trace (matTensorPow rho1Q n * T) = Matrix.trace (An * Bn) := by
    rw [hAn_eq]
    have hΔΔinv : Δ * Δinv = 1 := self_mul_matPow_neg hΓ _
    have hΔinvΔ : Δinv * Δ = 1 := matPow_neg_mul_self hΓ _
    calc Matrix.trace (matTensorPow rho1Q n * T)
        = Matrix.trace ((Δ * Δinv) * matTensorPow rho1Q n * (Δinv * Δ) * T) := by
          rw [hΔΔinv, hΔinvΔ, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.trace (Δ * (Δinv * matTensorPow rho1Q n * Δinv * (Δ * T))) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Δinv * matTensorPow rho1Q n * Δinv * (Δ * T)) * Δ) :=
          Matrix.trace_mul_comm Δ _
      _ = Matrix.trace ((Δinv * matTensorPow rho1Q n * Δinv) * (Δ * T * Δ)) := by
          simp only [Matrix.mul_assoc]
  -- Step 2: Apply `trace_mul_le_schatten` to `An` and `Bn`:
  have hsch := trace_mul_le_schatten hAn_pd.isPSD hBn_psd
    (p := pExp) (q := qExp) (by unfold pExp; norm_num) (by unfold qExp; norm_num)
    (by unfold pExp qExp; norm_num)
  rw [← htr_prod] at hsch
  -- Step 3: Bound `(Tr(Bn^{qExp}).re)^{1/qExp} ≤ 2^{1/30001} * exp(-n * h * r)`!
  have hBn_pow : matPow hBn_psd.1 qExp = Bn ^ m := by
    have hqm : qExp = (m : ℝ) := by unfold qExp m; norm_num
    rw [hqm]; exact matPow_nat_of_isPSD hBn_psd m
  have hBn_tr_le : (Matrix.trace (matPow hBn_psd.1 qExp)).re ≤
      2 * Real.exp (-(n : ℝ) * r) := by
    rw [hBn_pow]
    have heff := trace_effect_pow_le_trace_mul hΓ hT hm1
    have hΓT : (Matrix.trace (altSum n * T)).re ≤ 2 * Real.exp (-(n : ℝ) * r) := by
      unfold altSum
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      unfold compTypeIIError at hβ
      have hP := le_trans (le_max_left _ _) hβ
      have hQ := le_trans (le_max_right _ _) hβ
      calc (Matrix.trace (matTensorPow P_alt n * T)).re +
             (Matrix.trace (matTensorPow Q_alt n * T)).re
          ≤ Real.exp (-(n : ℝ) * r) + Real.exp (-(n : ℝ) * r) := add_le_add hP hQ
        _ = 2 * Real.exp (-(n : ℝ) * r) := (two_mul _).symm
    exact le_trans heff hΓT
  have hBn_tr_nn : 0 ≤ (Matrix.trace (matPow hBn_psd.1 qExp)).re :=
    (isPSD_matCFC hBn_psd.1 fun i =>
      Real.rpow_nonneg (hBn_psd.eigenvalues_nonneg i) qExp).trace_re_nonneg
  have hBn_factor : ((Matrix.trace (matPow hBn_psd.1 qExp)).re) ^ (1 / qExp) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(n : ℝ) * h * r) := by
    have h1q : 1 / qExp = h := by unfold qExp h; norm_num
    rw [h1q]
    have hrpow1 : ((Matrix.trace (matPow hBn_psd.1 qExp)).re) ^ h ≤
        (2 * Real.exp (-(n : ℝ) * r)) ^ h :=
      Real.rpow_le_rpow hBn_tr_nn hBn_tr_le (by unfold h; norm_num)
    have hmul_rpow : (2 * Real.exp (-(n : ℝ) * r)) ^ h =
        (2 : ℝ) ^ h * Real.exp (-(n : ℝ) * h * r) := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt (Real.exp_pos _)), ← Real.exp_mul]
      congr 2; ring
    have h2_le : (2 : ℝ) ^ h ≤ (2 : ℝ) ^ ((1 : ℝ) / 30001) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold h; norm_num)
    rw [hmul_rpow] at hrpow1
    exact le_trans hrpow1 (mul_le_mul_of_nonneg_right h2_le (le_of_lt (Real.exp_pos _)))
  -- Step 4: Bound `(Tr(An^{pExp}).re)^{1/pExp} ≤ ((Tr(X1_cts^{pExp}).re)^{1 - h})^n`!
  let At := Cᴴ * C
  have hAt_eq : At = Rn * matPow hΓ.1 (-h) * Rn := by
    simp only [At, C, conjTranspose_mul, hΔinvH.eq, hRnH.eq]
    have hΔinv2 : Δinv * Δinv = matPow hΓ.1 (-h) := by
      unfold Δinv
      rw [matPow_add hΓ]
      congr 1; unfold m h; norm_num
    calc (Rn * Δinv) * (Δinv * Rn) = Rn * (Δinv * Δinv) * Rn := by simp only [Matrix.mul_assoc]
      _ = Rn * matPow hΓ.1 (-h) * Rn := by rw [hΔinv2]
  have hAt_pd : IsPD At := by
    rw [hAt_eq]
    exact isPD_conj_hermitian_inv hRnH (matPow_neg_mul_self hρn _) (isPD_matPow hΓ (-h))
  have hpolar : (Matrix.trace (matPow hAn_pd.1 pExp)).re =
      (Matrix.trace (matPow hAt_pd.1 pExp)).re :=
    congrArg Complex.re (trace_matPow_mul_conjTranspose_eq hC_inv hAn_pd hAt_pd pExp)
  -- Operator domination `Γ_n^{-h} ≼ₗ (M_cts^{-2h})^{⊗ n}` from `M_cts_tensorPow_le_sqrt_altSum`!
  have hdom_inv : matPow hΓ.1 (-h) ≼ₗ matPow hMn.1 (-(1 / 16384 : ℝ)) := by
    have hbase := M_cts_tensorPow_le_sqrt_altSum n
    have hdyad := loewner_dyadic_pow_mono hMn (isPD_matPow hΓ (1 / 2)) hbase 14
    have h14_M : ((1 / 2 : ℝ) ^ 14) = (1 / 16384 : ℝ) := by norm_num
    have h14_Γ : matPow (isPD_matPow hΓ (1 / 2)).1 ((1 / 2 : ℝ) ^ 14) = matPow hΓ.1 h := by
      change matPow (isHermitian_matPow hΓ.1 (1 / 2)) ((1 / 2 : ℝ) ^ 14) = matPow hΓ.1 h
      rw [matPow_rpow hΓ]; congr 1; unfold h; norm_num
    rw [h14_Γ, h14_M] at hdyad
    have hinv := loewner_inv_antitone (isPD_matPow hMn (1 / 16384 : ℝ)) (isPD_matPow hΓ h) hdyad
    have hinv_Γ : matPow (isPD_matPow hΓ h).1 (-1) = matPow hΓ.1 (-h) := by
      change matPow (isHermitian_matPow hΓ.1 h) (-1) = matPow hΓ.1 (-h)
      rw [matPow_rpow hΓ]; congr 1; ring
    have hinv_M : matPow (isPD_matPow hMn (1 / 16384 : ℝ)).1 (-1) =
        matPow hMn.1 (-(1 / 16384 : ℝ)) := by
      change matPow (isHermitian_matPow hMn.1 (1 / 16384 : ℝ)) (-1) = _
      rw [matPow_rpow hMn]; congr 1; norm_num
    rwa [hinv_Γ, hinv_M] at hinv
  have hAt_le_X1n : At ≼ₗ matTensorPow X1_cts n := by
    have hc := hdom_inv.conj Rn
    rw [hRnH.eq, ← hAt_eq] at hc
    have hrhs_eq : Rn * matPow hMn.1 (-(1 / 16384 : ℝ)) * Rn = matTensorPow X1_cts n := by
      unfold Rn
      rw [matPow_matTensorPow isPD_rho1Q (1 / 2) n,
        matPow_matTensorPow isPD_M_cts (-(1 / 16384 : ℝ)) n,
        matTensorPow_mul, matTensorPow_mul]
      rfl
    rwa [hrhs_eq] at hc
  have htr_At_le : (Matrix.trace (matPow hAt_pd.1 pExp)).re ≤
      ((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ n := by
    have hmono := trace_matPow_mono_of_gt_one hd_pos hAt_pd
      (isPD_matTensorPow isPD_X1_cts n) hAt_le_X1n (p := pExp) (by unfold pExp; norm_num)
    rw [matPow_matTensorPow isPD_X1_cts pExp n,
      matTensorPow_trace_re (isHermitian_matPow isPD_X1_cts.1 pExp) n] at hmono
    exact hmono
  have hAn_factor : ((Matrix.trace (matPow hAn_pd.1 pExp)).re) ^ (1 / pExp) ≤
      (((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ (32767 / 32768 : ℝ)) ^ n := by
    rw [hpolar]
    have h1p : 1 / pExp = (32767 / 32768 : ℝ) := by unfold pExp; norm_num
    rw [h1p]
    have hAt_nn : 0 ≤ (Matrix.trace (matPow hAt_pd.1 pExp)).re :=
      le_of_lt ((isPD_matPow hAt_pd pExp).trace_re_pos hd_pos)
    have hX1_pos : 0 < (Matrix.trace (matPow isPD_X1_cts.1 pExp)).re :=
      (isPD_matPow isPD_X1_cts pExp).trace_re_pos (by decide)
    have hr1 := Real.rpow_le_rpow (z := (32767 / 32768 : ℝ)) hAt_nn htr_At_le (by norm_num)
    have hpow_comm : (((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ n) ^ (32767 / 32768 : ℝ) =
        (((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ (32767 / 32768 : ℝ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX1_pos), mul_comm (n : ℝ),
        Real.rpow_mul (le_of_lt hX1_pos), Real.rpow_natCast]
    rwa [hpow_comm] at hr1
  -- Step 5: Combine `hAn_factor`, `hBn_factor`, and `X1_cts_log_schatten_bound hr`!
  have hAn_nn : 0 ≤ ((Matrix.trace (matPow hAn_pd.1 pExp)).re) ^ (1 / pExp) :=
    Real.rpow_nonneg (le_of_lt ((isPD_matPow hAn_pd pExp).trace_re_pos hd_pos)) _
  have hBn_nn : 0 ≤ ((Matrix.trace (matPow hBn_psd.1 qExp)).re) ^ (1 / qExp) :=
    Real.rpow_nonneg hBn_tr_nn _
  have hX1_pos : 0 < (Matrix.trace (matPow isPD_X1_cts.1 pExp)).re :=
    (isPD_matPow isPD_X1_cts pExp).trace_re_pos (by decide)
  have hX1_pow_nn : 0 ≤ (((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ (32767 / 32768 : ℝ)) ^ n :=
    pow_nonneg (Real.rpow_nonneg (le_of_lt hX1_pos) _) n
  have hprod_le :
      ((Matrix.trace (matPow hAn_pd.1 pExp)).re) ^ (1 / pExp) *
        ((Matrix.trace (matPow hBn_psd.1 qExp)).re) ^ (1 / qExp) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 30001) *
        ((((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ (32767 / 32768 : ℝ)) ^ n *
          Real.exp (-(n : ℝ) * h * r)) := by
    have hm := mul_le_mul hAn_factor hBn_factor hBn_nn hX1_pow_nn
    calc ((Matrix.trace (matPow hAn_pd.1 pExp)).re) ^ (1 / pExp) *
           ((Matrix.trace (matPow hBn_psd.1 qExp)).re) ^ (1 / qExp)
        ≤ ((((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ (32767 / 32768 : ℝ)) ^ n) *
            ((2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(n : ℝ) * h * r)) := hm
      _ = (2 : ℝ) ^ ((1 : ℝ) / 30001) *
            ((((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ (32767 / 32768 : ℝ)) ^ n *
              Real.exp (-(n : ℝ) * h * r)) := by ring
  have hrate := X1_cts_log_schatten_bound hr
  have hexp_n :
      (((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ (32767 / 32768 : ℝ)) ^ n *
        Real.exp (-(n : ℝ) * h * r) ≤
      Real.exp (-(353 * (n : ℝ) / 538667955000)) := by
    have hrw1 : (((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re) ^ (32767 / 32768 : ℝ)) ^ n =
        Real.exp ((n : ℝ) * ((32767 / 32768 : ℝ) *
          Real.log ((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hX1_pos),
        Real.rpow_def_of_pos hX1_pos]
      congr 1; ring
    rw [hrw1, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hexp_arg :
        (n : ℝ) * ((32767 / 32768 : ℝ) *
          Real.log ((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re)) +
        (-(n : ℝ) * h * r) =
        (n : ℝ) * (((32767 / 32768 : ℝ) *
          Real.log ((Matrix.trace (matPow isPD_X1_cts.1 pExp)).re)) - h * r) := by ring
    rw [hexp_arg]
    have hmul_n := mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg n)
    have hrhs_arg : (n : ℝ) * (-(353 / 538667955000 : ℝ)) =
        -(353 * (n : ℝ) / 538667955000) := by ring
    dsimp only [pExp, h]
    rw [← hrhs_arg]
    exact hmul_n
  exact le_trans hsch (le_trans hprod_le
    (mul_le_mul_of_nonneg_left hexp_n (by positivity)))

/-- Two-sided non-degenerate finite-`n` bounds on `optCompNullSuccess n r` and `optCompTypeIError n r`
    for every `n ≥ 1` and `r ∈ [132014 / 1000000, 132023 / 1000000]`. -/
theorem optCompTesting_finite_n_bounds {r : ℝ} (hr : InExponentInterval r) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(n : ℝ) * r) ≤ optCompNullSuccess n r ∧
    optCompNullSuccess n r ≤
      (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000)) ∧
    1 - (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000)) ≤
      optCompTypeIError n r ∧
    optCompTypeIError n r ≤ 1 := by
  let c : ℝ := Real.exp (-(n : ℝ) * r)
  have hr_pos : 0 < r := by linarith [hr.1]
  have hc0 : 0 ≤ c := le_of_lt (Real.exp_pos _)
  have hc1 : c ≤ 1 := by
    unfold c; rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  -- Scalar multiple `T_c = c • 1` is a valid measurement effect achieving `β_n(T_c) = c` and `compNullSuccess = c`!
  let Tc : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := ((c : ℝ) : ℂ) • 1
  have hTc_eff : IsEffect Tc := isEffect_smul_one (2 ^ n) hc0 hc1
  have hTc_tr : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, IsFaithfulState ρ →
      (Matrix.trace (matTensorPow ρ n * Tc)).re = c := by
    intro ρ hρ
    simp only [Tc, Matrix.mul_smul, Matrix.trace_smul,
      trace_density_tensorPow_one hρ n, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hTc_β : compTypeIIError n Tc ≤ c := by
    unfold compTypeIIError
    rw [hTc_tr P_alt isFaithful_P_alt, hTc_tr Q_alt isFaithful_Q_alt, max_self]
  have hTc_S : compNullSuccess n Tc = c := by
    unfold compNullSuccess
    rw [hTc_tr rho1Q isFaithful_rho1Q, hTc_tr rho2Q isFaithful_rho2Q, min_self]
  -- Zero effect `T_0 = 0` achieves `compTypeIError n 0 = 1`!
  let T0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := 0
  have hT0_eff : IsEffect T0 := isEffect_zero (2 ^ n)
  have hT0_β : compTypeIIError n T0 ≤ c := by
    unfold compTypeIIError T0
    simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, max_self]
    exact hc0
  have hT0_α : compTypeIError n T0 = 1 := by
    rw [compTypeIError_eq_one_sub_compNullSuccess]
    unfold compNullSuccess T0
    simp
  let B_hi : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000))
  have hS_bdd : BddAbove {s : ℝ | ∃ T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      IsEffect T ∧ compTypeIIError n T ≤ c ∧ s = compNullSuccess n T} := by
    refine ⟨B_hi, ?_⟩
    rintro _ ⟨T, hTeff, hTβ, rfl⟩
    have h1 := true_composite_testing_exp_decay hr hn hTeff hTβ
    exact le_trans (min_le_left _ _) h1
  have hα_bdd : BddBelow {α : ℝ | ∃ T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      IsEffect T ∧ compTypeIIError n T ≤ c ∧ α = compTypeIError n T} := by
    refine ⟨1 - B_hi, ?_⟩
    rintro _ ⟨T, hTeff, hTβ, rfl⟩
    rw [compTypeIError_eq_one_sub_compNullSuccess]
    have h1 : compNullSuccess n T ≤ B_hi :=
      le_trans (min_le_left _ _) (true_composite_testing_exp_decay hr hn hTeff hTβ)
    linarith only [h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold optCompNullSuccess
    exact le_csSup hS_bdd ⟨Tc, hTc_eff, hTc_β, hTc_S.symm⟩
  · unfold optCompNullSuccess
    refine csSup_le ⟨c, ⟨Tc, hTc_eff, hTc_β, hTc_S.symm⟩⟩ ?_
    rintro _ ⟨T, hTeff, hTβ, rfl⟩
    exact le_trans (min_le_left _ _) (true_composite_testing_exp_decay hr hn hTeff hTβ)
  · unfold optCompTypeIError
    refine le_csInf ⟨1, ⟨T0, hT0_eff, hT0_β, hT0_α.symm⟩⟩ ?_
    rintro _ ⟨T, hTeff, hTβ, rfl⟩
    rw [compTypeIError_eq_one_sub_compNullSuccess]
    have h1 : compNullSuccess n T ≤ B_hi :=
      le_trans (min_le_left _ _) (true_composite_testing_exp_decay hr hn hTeff hTβ)
    linarith only [h1]
  · unfold optCompTypeIError
    exact csInf_le hα_bdd ⟨T0, hT0_eff, hT0_β, hT0_α.symm⟩

/-- **True Direct Error Exponent Vanishing Theorem**:
    Across the entire exponent interval `r ∈ [132014 / 1000000, 132023 / 1000000]`,
    `optCompTypeIError n r → 1` and `-(1 / n) * log(optCompTypeIError n r) → 0` as `n → ∞`! -/
theorem trueDirectExponent_tendsto_zero {r : ℝ} (hr : InExponentInterval r) :
    Tendsto (fun n : ℕ => optCompTypeIError n r) atTop (𝓝 (1 : ℝ)) ∧
    Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (optCompTypeIError n r)) atTop (𝓝 (0 : ℝ)) := by
  have hexp_zero : Tendsto
      (fun n : ℕ => (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000)))
      atTop (𝓝 (0 : ℝ)) := by
    have hlin : Tendsto (fun n : ℕ => (353 / 538667955000 : ℝ) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun n : ℕ => Real.exp (-((353 / 538667955000 : ℝ) * (n : ℝ))))
        atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hmul := hexp.const_mul ((2 : ℝ) ^ ((1 : ℝ) / 30001))
    simp only [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    congr 2; ring
  have hlo_one : Tendsto
      (fun n : ℕ => 1 - (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000)))
      atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub hexp_zero
  have hα_one : Tendsto (fun n : ℕ => optCompTypeIError n r) atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_one tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (optCompTesting_finite_n_bounds hr hn).2.2.1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (optCompTesting_finite_n_bounds hr hn).2.2.2
  refine ⟨hα_one, ?_⟩
  have hlog_zero : Tendsto (fun n : ℕ => Real.log (optCompTypeIError n r)) atTop (𝓝 (0 : ℝ)) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hα_one
    rw [Real.log_one] at h
    exact h
  have hinv_zero : Tendsto (fun n : ℕ => -(1 / (n : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  simpa using hinv_zero.mul hlog_zero

/-- **True Strong-Converse Exponent Lower Bound Theorem**:
    Across the entire exponent interval `r ∈ [132014 / 1000000, 132023 / 1000000]`:
    1) For every `n ≥ 1`,
       `-(1 / n) * log(optCompNullSuccess n r) ≥ 353 / 538667955000 - log 2 / (30001 * n)`;
    2) Eventually as `n → ∞`, `-(1 / n) * log(optCompNullSuccess n r) > 5 / 10000000000 > 0`. -/
theorem trueStrongConverse_lower_bound {r : ℝ} (hr : InExponentInterval r) :
    (∀ n : ℕ, 1 ≤ n →
      (353 / 538667955000 : ℝ) - Real.log 2 / (30001 * (n : ℝ)) ≤
        -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r)) ∧
    (∀ᶠ n : ℕ in atTop,
      (5 / 10000000000 : ℝ) < -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r)) := by
  have hfin : ∀ n : ℕ, 1 ≤ n →
      (353 / 538667955000 : ℝ) - Real.log 2 / (30001 * (n : ℝ)) ≤
        -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hb := optCompTesting_finite_n_bounds hr hn
    have hS_pos : 0 < optCompNullSuccess n r := lt_of_lt_of_le (Real.exp_pos _) hb.1
    have hlog_le := Real.log_le_log hS_pos hb.2.1
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos zero_lt_two _)) (ne_of_gt (Real.exp_pos _)),
      Real.log_rpow zero_lt_two, Real.log_exp] at hlog_le
    have hdiv := div_le_div_of_nonneg_right (neg_le_neg hlog_le) (le_of_lt hn_pos)
    have hlhs : -((1 / 30001 : ℝ) * Real.log 2 + -(353 * (n : ℝ) / 538667955000)) / (n : ℝ) =
        (353 / 538667955000 : ℝ) - Real.log 2 / (30001 * (n : ℝ)) := by
      field_simp [ne_of_gt hn_pos]; ring
    have hrhs : -Real.log (optCompNullSuccess n r) / (n : ℝ) =
        -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r) := by ring
    rwa [hlhs, hrhs] at hdiv
  refine ⟨hfin, ?_⟩
  have hl2_lt1 : Real.log 2 < 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) zero_lt_two
    have hne : Real.log 2 < (2 : ℝ) := by linarith
    -- Even tighter: `log 2 ≤ 69314718057 / 100000000000 < 1` from `log_one_add_div_one_sub_bounds`!
    have hb := (log_one_add_div_one_sub_bounds (z := (1 : ℝ) / 3) (by norm_num) (by norm_num) 1).2
    have hr2 : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
    rw [hr2] at hb
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    linarith
  -- For `n ≥ 216000`, `log 2 / (30001 * n) < 1 / (30001 * 216000) < 353 / 538667955000 - 5 / 10^10`!
  filter_upwards [eventually_ge_atTop 216000] with n hn
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hle := hfin n hn1
  have hn_cast : (216000 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hpen : Real.log 2 / (30001 * (n : ℝ)) < (1 : ℝ) / (30001 * 216000) := by
    have h1 : Real.log 2 / (30001 * (n : ℝ)) ≤ Real.log 2 / (30001 * 216000 : ℝ) :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num) (by linarith)
    have h2 : Real.log 2 / (30001 * 216000 : ℝ) < (1 : ℝ) / (30001 * 216000) :=
      div_lt_div_of_pos_right hl2_lt1 (by norm_num)
    exact lt_of_le_of_lt h1 h2
  have hgap : (5 / 10000000000 : ℝ) + (1 : ℝ) / (30001 * 216000) < (353 / 538667955000 : ℝ) := by
    norm_num
  linarith

/-- **Pillar 2 Master Theorem (`Q15` Four Rational Qubits Matrix-Level Double Strictness of FMVW 2025)**:
    For the explicit four rational full-rank Pauli qubit density matrices
    `ρ₁ = (I - Y/2)/2`, `ρ₂ = (I - 2Y/3)/2`, `P = (I + Z/20)/2`, `Q = (I + X/20)/2`
    and EVERY Type-II exponent exponent `r ∈ [132014 / 1000000, 132023 / 1000000]`:
    1. **Physical Validity**: `ρ₁, ρ₂, P, Q` are faithful qubit states with `[ρ₁, ρ₂] = 0` and `[P, Q] ≠ 0`;
    2. **Oriented Circle Matrix Certificate**: `M_cts ≻ 0` satisfies `M_cts^{⊗ n} ≼ₗ (P^{⊗ n} + Q^{⊗ n})^{1/2}`
       for all `n ∈ ℕ`, and for every `n ≥ 1` and every effect `0 ≼ₗ T_n ≼ₗ I` on `(ℂ²)^{⊗ n}` with
       `max(Tr(P^{⊗ n} T_n).re, Tr(Q^{⊗ n} T_n).re) ≤ exp(-n r)`,
       `Tr(ρ₁^{⊗ n} T_n).re ≤ 2^{1 / 30001} * exp(-353 * n / 538667955000)`;
    3. **Direct Bound Strict Looseness ((X.168) > 0 = True Direct Exponent)**:
       `-(1 / n) * log(optCompTypeIError n r) → 0`, whereas
       `fmvwDirectBound r > 1 / 4999950000 > 2 / 10000000000 > 0`;
    4. **Strong-Converse Bound Strict Looseness (True Strong-Converse ≥ 353 / 538667955000 > 5×10⁻¹⁰ > 0 = (X.169))**:
       For all `t ∈ ℝ`, `fmvwStrongConvSup rho1Q isPD_rho1Q r t = 0` and
       `fmvwStrongConvSup rho2Q isPD_rho2Q r t = 0` (with negative interior values for all `h ∈ (0, 1)`),
       whereas for all `n ≥ 1`,
       `-(1 / n) * log(optCompNullSuccess n r) ≥ 353 / 538667955000 - log 2 / (30001 * n)`
       and eventually `-(1 / n) * log(optCompNullSuccess n r) > 5 / 10000000000 > 0`. -/
theorem q15_fmvw_double_strictness_master :
    (IsFaithfulState rho1Q ∧ IsFaithfulState rho2Q ∧
      IsFaithfulState P_alt ∧ IsFaithfulState Q_alt ∧
      rho1Q * rho2Q = rho2Q * rho1Q ∧ P_alt * Q_alt ≠ Q_alt * P_alt) ∧
    (IsPD M_cts ∧ ∀ n : ℕ, matTensorPow M_cts n ≼ₗ matPow (isPD_altSum n).1 (1 / 2)) ∧
    (∀ r : ℝ, InExponentInterval r →
      -- (a) Finite-`n` exponential decay for ALL measurement effects `0 ≼ₗ T_n ≼ₗ I`
      (∀ (n : ℕ), 1 ≤ n → ∀ (T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        IsEffect T → compTypeIIError n T ≤ Real.exp (-(n : ℝ) * r) →
        (Matrix.trace (matTensorPow rho1Q n * T)).re ≤
          (2 : ℝ) ^ ((1 : ℝ) / 30001) * Real.exp (-(353 * (n : ℝ) / 538667955000))) ∧
      -- (b) Direct bound strict gap: true direct exponent `= 0 < 1/4999950000 < fmvwDirectBound r`
      (Tendsto (fun n : ℕ => optCompTypeIError n r) atTop (𝓝 (1 : ℝ)) ∧
        Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (optCompTypeIError n r)) atTop (𝓝 (0 : ℝ)) ∧
        (1 : ℝ) / 4999950000 < fmvwDirectBound r ∧
        (2 : ℝ) / 10000000000 < fmvwDirectBound r) ∧
      -- (c) Strong-converse strict gap: published `= 0 < 5×10⁻¹⁰ < 353/538667955000 ≤ true rate`
      ((∀ t : ℝ, fmvwStrongConvSup rho1Q isPD_rho1Q r t = 0 ∧
          fmvwStrongConvSup rho2Q isPD_rho2Q r t = 0) ∧
        (5 / 10000000000 : ℝ) < (353 / 538667955000 : ℝ) ∧
        (∀ n : ℕ, 1 ≤ n →
          (353 / 538667955000 : ℝ) - Real.log 2 / (30001 * (n : ℝ)) ≤
            -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r)) ∧
        (∀ᶠ n : ℕ in atTop,
          (5 / 10000000000 : ℝ) < -(1 / (n : ℝ)) * Real.log (optCompNullSuccess n r)))) := by
  refine ⟨⟨isFaithful_rho1Q, isFaithful_rho2Q, isFaithful_P_alt, isFaithful_Q_alt,
      rho1Q_comm_rho2Q, P_alt_noncomm_Q_alt⟩,
    ⟨isPD_M_cts, M_cts_tensorPow_le_sqrt_altSum⟩, ?_⟩
  intro r hr
  have hdir_true := trueDirectExponent_tendsto_zero hr
  have hdir_fmvw := fmvwDirectBound_gt hr
  have hsc_true := trueStrongConverse_lower_bound hr
  refine ⟨fun n hn T hT hβ => true_composite_testing_exp_decay hr hn hT hβ,
    ⟨hdir_true.1, hdir_true.2, hdir_fmvw.1, hdir_fmvw.2⟩,
    ⟨fun t => fmvwStrongConvSup_eq_zero hr t, by norm_num, hsc_true.1, hsc_true.2⟩⟩

end QuantumCritical
