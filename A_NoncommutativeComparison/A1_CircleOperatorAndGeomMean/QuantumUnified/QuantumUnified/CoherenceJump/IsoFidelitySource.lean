module

public import QuantumUnified.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Infinitesimal Source Coherence Iso-Fidelity Family (`Q11 Main VI §3`)

Formalizes the 2-dimensional source state family `X_0(u, t), X_1(u, t)` for `u ∈ (0, 1)`
and `t ∈ [0, √(1 - u²))` on the unified `QuantumUnified/Basic.lean` foundation:
1. Both `X_0(u, t)` and `X_1(u, t)` are strictly positive definite trace-one density matrices
   (`IsFaithfulExperiment (coherentSourceExp u t)`);
2. Explicit positive definite diagonal scaling operator `L(u)` satisfies
   `X_1(u, t) = L(u) * X_0(u, t) * L(u)`, yielding an explicit closed-form matrix square-root
   certificate proving that the Uhlmann quantum fidelity `F(X_0(u, t), X_1(u, t)) = √(1 - u²)`
   is **strictly independent of the coherence parameter `t`**;
3. Exact commutation characterization `X_0(u, t) * X_1(u, t) = X_1(u, t) * X_0(u, t) ↔ t = 0`,
   with exact Frobenius distance squared `t² / 2` to the commuting benchmark `(X_0(u, 0), X_1(u, 0))`
   vanishing arbitrarily as `t ↓ 0`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumUnified.CoherenceJump

open Matrix BigOperators QuantumUnified
open scoped ComplexConjugate

/-! ## 1. Matrix Square-Root & Uhlmann Quantum Fidelity Predicate -/

/-- `R` is a positive semidefinite matrix square root of `A`: `IsPSD R` and `R * R = A`. -/
def IsPSDSqrt {d : ℕ} (A R : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsPSD R ∧ R * R = A

/-- Matrix-level Uhlmann root fidelity relation `F(ρ, σ) = Re Tr(√(√ρ σ √ρ))`:
    witnessed by true positive semidefinite matrix square roots `R = √ρ` and `M = √(R σ R)`. -/
def HasQuantumFidelity {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) (f : ℝ) : Prop :=
  ∃ R M : Matrix (Fin d) (Fin d) ℂ,
    IsPSDSqrt ρ R ∧ IsPSDSqrt (R * σ * R) M ∧ (Matrix.trace M).re = f

/-- Universal scaling fidelity lemma: whenever `σ = L * ρ * L` for a positive semidefinite
    operator `L`, ANY positive semidefinite square root `R` of `ρ` induces the exact positive
    semidefinite square root `M = R * L * R` of `R * σ * R`, with trace `Re Tr(ρ * L)`. -/
theorem fidelity_of_psd_scaling {d : ℕ} {ρ σ L R : Matrix (Fin d) (Fin d) ℂ}
    (hR : IsPSDSqrt ρ R) (hL : IsPSD L) (hscale : σ = L * ρ * L) :
    IsPSDSqrt (R * σ * R) (R * L * R) ∧
      (Matrix.trace (R * L * R)).re = (Matrix.trace (ρ * L)).re := by
  have hRherm : Rᴴ = R := hR.1.1.eq
  have hM_psd : IsPSD (R * L * R) := by
    have hc := hL.conj R
    rwa [hRherm] at hc
  have hM_sq : (R * L * R) * (R * L * R) = R * σ * R := by
    calc
      (R * L * R) * (R * L * R) = R * (L * (R * R) * L) * R := by simp [Matrix.mul_assoc]
      _ = R * (L * ρ * L) * R := by rw [hR.2]
      _ = R * σ * R := by rw [← hscale]
  have htr : Matrix.trace (R * L * R) = Matrix.trace (ρ * L) := by
    calc
      Matrix.trace (R * L * R) = Matrix.trace ((R * L) * R) := rfl
      _ = Matrix.trace (R * (R * L)) := Matrix.trace_mul_comm (R * L) R
      _ = Matrix.trace ((R * R) * L) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * L) := by rw [hR.2]
  exact ⟨⟨hM_psd, hM_sq⟩, congrArg Complex.re htr⟩

/-! ## 2. The 2D Coherent Iso-Fidelity Source Family `X_0(u, t), X_1(u, t)` -/

/-- First source state `X_0(u, t) = (1/2) [[1 + u, t], [t, 1 - u]]`. -/
def sourceX0 (u t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + u) / 2 : ℝ) : ℂ), (((t / 2 : ℝ) : ℂ));
     (((t / 2 : ℝ) : ℂ)), (((1 - u) / 2 : ℝ) : ℂ)]

/-- Second source state `X_1(u, t) = (1/2) [[1 - u, t], [t, 1 + u]]`. -/
def sourceX1 (u t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 - u) / 2 : ℝ) : ℂ), (((t / 2 : ℝ) : ℂ));
     (((t / 2 : ℝ) : ℂ)), (((1 + u) / 2 : ℝ) : ℂ)]

/-- Bundled 2-hypothesis 2D quantum statistical experiment `X(u, t) = (X_0(u, t), X_1(u, t))`. -/
def coherentSourceExp (u t : ℝ) : Experiment 2 2 :=
  ![sourceX0 u t, sourceX1 u t]

lemma sourceX0_hermitian (u t : ℝ) : (sourceX0 u t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sourceX0, conjTranspose_apply]

lemma sourceX1_hermitian (u t : ℝ) : (sourceX1 u t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sourceX1, conjTranspose_apply]

lemma sourceX0_trace (u t : ℝ) : Matrix.trace (sourceX0 u t) = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, sourceX0,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr : (1 + u) / 2 + (1 - u) / 2 = (1 : ℝ) := by ring
  exact_mod_cast hr

lemma sourceX1_trace (u t : ℝ) : Matrix.trace (sourceX1 u t) = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, sourceX1,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr : (1 - u) / 2 + (1 + u) / 2 = (1 : ℝ) := by ring
  exact_mod_cast hr

lemma quad_2x2_real_sym (a b c : ℝ) (v : Fin 2 → ℂ) :
    (vecQuad !![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)] v).re =
      a * ((v 0).re ^ 2 + (v 0).im ^ 2) +
      2 * b * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      c * ((v 1).re ^ 2 + (v 1).im ^ 2) := by
  unfold vecQuad
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def,
    Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma pos_quad_of_det_pos {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    0 < (vecQuad !![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)] v).re := by
  rw [quad_2x2_real_sym]
  have hident :
      a * ((v 0).re ^ 2 + (v 0).im ^ 2) +
      2 * b * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      c * ((v 1).re ^ 2 + (v 1).im ^ 2) =
      ((a * (v 0).re + b * (v 1).re) ^ 2 + (a * (v 0).im + b * (v 1).im) ^ 2 +
       (a * c - b ^ 2) * ((v 1).re ^ 2 + (v 1).im ^ 2)) / a := by
    field_simp [ne_of_gt ha]
    ring
  rw [hident]
  apply div_pos _ ha
  by_cases hv1 : (v 1).re ^ 2 + (v 1).im ^ 2 = 0
  · have hr1 : (v 1).re = 0 := by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
    have hi1 : (v 1).im = 0 := by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
    have hv1z : v 1 = 0 := Complex.ext hr1 hi1
    have hv0z : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext j; fin_cases j
      · exact h0
      · exact hv1z
    have hn0 : 0 < (v 0).re ^ 2 + (v 0).im ^ 2 := by
      have hns := Complex.normSq_pos.mpr hv0z
      rw [Complex.normSq_apply] at hns
      nlinarith
    rw [hr1, hi1]
    nlinarith [sq_pos_of_pos ha]
  · have hv1_pos : 0 < (v 1).re ^ 2 + (v 1).im ^ 2 := by
      have hnn : 0 ≤ (v 1).re ^ 2 + (v 1).im ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact lt_of_le_of_ne hnn (Ne.symm hv1)
    have hprod : 0 < (a * c - b ^ 2) * ((v 1).re ^ 2 + (v 1).im ^ 2) :=
      mul_pos hdet hv1_pos
    nlinarith [sq_nonneg (a * (v 0).re + b * (v 1).re),
               sq_nonneg (a * (v 0).im + b * (v 1).im)]

lemma source_gap_pos {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ht0 : 0 ≤ t) (ht : t < Real.sqrt (1 - u ^ 2)) :
    0 < 1 - u ^ 2 - t ^ 2 := by
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  have htsq : t ^ 2 < (Real.sqrt (1 - u ^ 2)) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - u ^ 2)]) ht
  rw [Real.sq_sqrt h1u] at htsq
  linarith

/-- Theorem (Part ①): For all `u ∈ (0, 1)` and `t ∈ [0, √(1 - u²))`, both `X_0(u, t)` and
    `X_1(u, t)` are strictly positive definite trace-one density matrices. -/
theorem coherentSource_isFaithful {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ht0 : 0 ≤ t) (ht : t < Real.sqrt (1 - u ^ 2)) :
    IsFaithfulExperiment (coherentSourceExp u t) := by
  have hgap := source_gap_pos hu0 hu1 ht0 ht
  intro i
  fin_cases i
  · change IsFaithfulState (sourceX0 u t)
    refine ⟨⟨sourceX0_hermitian u t, fun v hv => ?_⟩, sourceX0_trace u t⟩
    exact pos_quad_of_det_pos (by linarith) (by nlinarith) v hv
  · change IsFaithfulState (sourceX1 u t)
    refine ⟨⟨sourceX1_hermitian u t, fun v hv => ?_⟩, sourceX1_trace u t⟩
    exact pos_quad_of_det_pos (by linarith) (by nlinarith) v hv

/-! ## 3. Positive Diagonal Scaling `L(u)` and `t`-Independent Matrix Fidelity -/

/-- Positive definite diagonal scaling operator `L(u) = diag(√((1-u)/(1+u)), √((1+u)/(1-u)))`. -/
def scaleOp (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt ((1 - u) / (1 + u)) : ℂ), ((0 : ℝ) : ℂ);
     ((0 : ℝ) : ℂ), (Real.sqrt ((1 + u) / (1 - u)) : ℂ)]

theorem scaleOp_isPD {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : IsPD (scaleOp u) := by
  have h1 : 0 < (1 - u) / (1 + u) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  have hs1 : 0 < Real.sqrt ((1 - u) / (1 + u)) := Real.sqrt_pos.mpr h1
  have hs2 : 0 < Real.sqrt ((1 + u) / (1 - u)) := Real.sqrt_pos.mpr h2
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [scaleOp, conjTranspose_apply]
  · exact pos_quad_of_det_pos hs1 (by nlinarith [mul_pos hs1 hs2]) v hv

/-- Exact matrix congruence identity `X_1(u, t) = L(u) * X_0(u, t) * L(u)` for ALL `t`. -/
theorem sourceX1_eq_scale_sourceX0 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ) :
    sourceX1 u t = scaleOp u * sourceX0 u t * scaleOp u := by
  have hp : 0 < 1 + u := by linarith
  have hm : 0 < 1 - u := by linarith
  have hsq1 : Real.sqrt ((1 - u) / (1 + u)) * Real.sqrt ((1 - u) / (1 + u)) =
      (1 - u) / (1 + u) := Real.mul_self_sqrt (le_of_lt (div_pos hm hp))
  have hsq2 : Real.sqrt ((1 + u) / (1 - u)) * Real.sqrt ((1 + u) / (1 - u)) =
      (1 + u) / (1 - u) := Real.mul_self_sqrt (le_of_lt (div_pos hp hm))
  have hprod : Real.sqrt ((1 - u) / (1 + u)) * Real.sqrt ((1 + u) / (1 - u)) = 1 := by
    rw [← Real.sqrt_mul (le_of_lt (div_pos hm hp))]
    have hmul : ((1 - u) / (1 + u)) * ((1 + u) / (1 - u)) = 1 := by
      field_simp [ne_of_gt hp, ne_of_gt hm]
    rw [hmul, Real.sqrt_one]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [sourceX1, sourceX0, scaleOp, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.isValue,
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    have hcalc : (1 - u) / 2 =
        Real.sqrt ((1 - u) / (1 + u)) * ((1 + u) / 2) * Real.sqrt ((1 - u) / (1 + u)) := by
      calc
        (1 - u) / 2 = ((1 - u) / (1 + u)) * ((1 + u) / 2) := by field_simp [ne_of_gt hp]
        _ = (Real.sqrt ((1 - u) / (1 + u)) * Real.sqrt ((1 - u) / (1 + u))) * ((1 + u) / 2) := by
          rw [hsq1]
        _ = Real.sqrt ((1 - u) / (1 + u)) * ((1 + u) / 2) * Real.sqrt ((1 - u) / (1 + u)) := by
          ring
    exact_mod_cast hcalc
  · simp only [sourceX1, sourceX0, scaleOp, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add]
    have hcalc : t / 2 =
        Real.sqrt ((1 - u) / (1 + u)) * (t / 2) * Real.sqrt ((1 + u) / (1 - u)) := by
      calc
        t / 2 = 1 * (t / 2) := (one_mul _).symm
        _ = (Real.sqrt ((1 - u) / (1 + u)) * Real.sqrt ((1 + u) / (1 - u))) * (t / 2) := by
          rw [hprod]
        _ = Real.sqrt ((1 - u) / (1 + u)) * (t / 2) * Real.sqrt ((1 + u) / (1 - u)) := by ring
    exact_mod_cast hcalc
  · simp only [sourceX1, sourceX0, scaleOp, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, zero_add]
    have hcalc : t / 2 =
        Real.sqrt ((1 + u) / (1 - u)) * (t / 2) * Real.sqrt ((1 - u) / (1 + u)) := by
      calc
        t / 2 = 1 * (t / 2) := (one_mul _).symm
        _ = (Real.sqrt ((1 - u) / (1 + u)) * Real.sqrt ((1 + u) / (1 - u))) * (t / 2) := by
          rw [hprod]
        _ = Real.sqrt ((1 + u) / (1 - u)) * (t / 2) * Real.sqrt ((1 - u) / (1 + u)) := by ring
    exact_mod_cast hcalc
  · simp only [sourceX1, sourceX0, scaleOp, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one,
      Fin.isValue, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]
    have hcalc : (1 + u) / 2 =
        Real.sqrt ((1 + u) / (1 - u)) * ((1 - u) / 2) * Real.sqrt ((1 + u) / (1 - u)) := by
      calc
        (1 + u) / 2 = ((1 + u) / (1 - u)) * ((1 - u) / 2) := by field_simp [ne_of_gt hm]
        _ = (Real.sqrt ((1 + u) / (1 - u)) * Real.sqrt ((1 + u) / (1 - u))) * ((1 - u) / 2) := by
          rw [hsq2]
        _ = Real.sqrt ((1 + u) / (1 - u)) * ((1 - u) / 2) * Real.sqrt ((1 + u) / (1 - u)) := by
          ring
    exact_mod_cast hcalc

/-- Explicit closed-form positive definite square root `√(X_0(u, t))` via 2×2 Cayley-Hamilton:
    `R(u, t) = (X_0(u, t) + δ I) / √(1 + 2δ)` where `δ = √(1 - u² - t²) / 2`. -/
def sqrtSourceX0 (u t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let δ := Real.sqrt (1 - u ^ 2 - t ^ 2) / 2
  let s := Real.sqrt (1 + 2 * δ)
  ((1 / s : ℝ) : ℂ) • (sourceX0 u t + ((δ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem sqrtSourceX0_isPSDSqrt {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ht0 : 0 ≤ t) (ht : t < Real.sqrt (1 - u ^ 2)) :
    IsPSDSqrt (sourceX0 u t) (sqrtSourceX0 u t) := by
  have hgap := source_gap_pos hu0 hu1 ht0 ht
  set δ := Real.sqrt (1 - u ^ 2 - t ^ 2) / 2
  set s := Real.sqrt (1 + 2 * δ)
  have hδ : 0 ≤ δ := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hs_arg : 0 < 1 + 2 * δ := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_arg
  have hX0_psd : IsPSD (sourceX0 u t) :=
    ((coherentSource_isFaithful hu0 hu1 ht0 ht) 0).1.isPSD
  have hsum_psd : IsPSD (sourceX0 u t + (δ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    hX0_psd.add ((isPSD_one 2).smul_real hδ)
  have hR_psd : IsPSD (sqrtSourceX0 u t) :=
    hsum_psd.smul_real (div_nonneg zero_le_one (le_of_lt hs_pos))
  refine ⟨hR_psd, ?_⟩
  have hδ_sq : δ * δ = (1 - u ^ 2 - t ^ 2) / 4 := by
    dsimp [δ]
    have hsq := Real.mul_self_sqrt (le_of_lt hgap)
    linarith [show (Real.sqrt (1 - u ^ 2 - t ^ 2) / 2) * (Real.sqrt (1 - u ^ 2 - t ^ 2) / 2) =
      (Real.sqrt (1 - u ^ 2 - t ^ 2) * Real.sqrt (1 - u ^ 2 - t ^ 2)) / 4 by ring]
  have hs_sq : s * s = 1 + 2 * δ := Real.mul_self_sqrt (le_of_lt hs_arg)
  have hδ_sq_c : (δ : ℂ) * (δ : ℂ) = ((1 : ℂ) - (u : ℂ) ^ 2 - (t : ℂ) ^ 2) / 4 := by
    have hc : ((δ * δ : ℝ) : ℂ) = (((1 - u ^ 2 - t ^ 2) / 4 : ℝ) : ℂ) :=
      congrArg Complex.ofReal hδ_sq
    push_cast at hc
    exact hc
  have hCH : (sourceX0 u t + (δ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (sourceX0 u t + (δ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((1 + 2 * δ : ℝ) : ℂ) • sourceX0 u t := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [sourceX0, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.isValue, smul_eq_mul]
      push_cast
      norm_num
      linear_combination hδ_sq_c
    · simp only [sourceX0, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue]
      push_cast
      norm_num
      ring
    · simp only [sourceX0, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue]
      push_cast
      norm_num
      ring
    · simp only [sourceX0, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Fin.mk_one, Fin.isValue]
      push_cast
      norm_num
      linear_combination hδ_sq_c
  change (((1 / s : ℝ) : ℂ) • (sourceX0 u t + (δ : ℂ) • 1)) *
      (((1 / s : ℝ) : ℂ) • (sourceX0 u t + (δ : ℂ) • 1)) = sourceX0 u t
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hCH, smul_smul]
  have hsc_r : (1 / s) * (1 / s) * (1 + 2 * δ) = (1 : ℝ) := by
    rw [← hs_sq]
    field_simp [ne_of_gt hs_pos]
  have hsc : (((1 / s : ℝ) : ℂ) * ((1 / s : ℝ) : ℂ)) * ((1 + 2 * δ : ℝ) : ℂ) = 1 := by
    exact_mod_cast hsc_r
  rw [hsc, one_smul]

/-- Theorem (Part ②): The matrix-level Uhlmann quantum fidelity `F(X_0(u, t), X_1(u, t))`
    equals `√(1 - u²)`, strictly independent of the coherence parameter `t`! -/
theorem coherentSource_isoFidelity {u t : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (ht0 : 0 ≤ t) (ht : t < Real.sqrt (1 - u ^ 2)) :
    HasQuantumFidelity (sourceX0 u t) (sourceX1 u t) (Real.sqrt (1 - u ^ 2)) := by
  have hR := sqrtSourceX0_isPSDSqrt hu0 hu1 ht0 ht
  have hL := (scaleOp_isPD hu0 hu1).isPSD
  have hscale := sourceX1_eq_scale_sourceX0 hu0 hu1 t
  obtain ⟨hM, htr⟩ := fidelity_of_psd_scaling hR hL hscale
  refine ⟨sqrtSourceX0 u t, sqrtSourceX0 u t * scaleOp u * sqrtSourceX0 u t, hR, hM, ?_⟩
  rw [htr]
  have hp : 0 < 1 + u := by linarith
  have hm : 0 < 1 - u := by linarith
  have hterm1 : ((1 + u) / 2) * Real.sqrt ((1 - u) / (1 + u)) =
      Real.sqrt (1 - u ^ 2) / 2 := by
    have h1 : (1 + u) * Real.sqrt ((1 - u) / (1 + u)) = Real.sqrt (1 - u ^ 2) := by
      calc
        (1 + u) * Real.sqrt ((1 - u) / (1 + u))
            = Real.sqrt ((1 + u) ^ 2) * Real.sqrt ((1 - u) / (1 + u)) := by
              rw [Real.sqrt_sq (le_of_lt hp)]
        _ = Real.sqrt ((1 + u) ^ 2 * ((1 - u) / (1 + u))) :=
              (Real.sqrt_mul (sq_nonneg (1 + u)) _).symm
        _ = Real.sqrt (1 - u ^ 2) := by
              congr 1; field_simp [ne_of_gt hp]; ring
    linarith
  have hterm2 : ((1 - u) / 2) * Real.sqrt ((1 + u) / (1 - u)) =
      Real.sqrt (1 - u ^ 2) / 2 := by
    have h2 : (1 - u) * Real.sqrt ((1 + u) / (1 - u)) = Real.sqrt (1 - u ^ 2) := by
      calc
        (1 - u) * Real.sqrt ((1 + u) / (1 - u))
            = Real.sqrt ((1 - u) ^ 2) * Real.sqrt ((1 + u) / (1 - u)) := by
              rw [Real.sqrt_sq (le_of_lt hm)]
        _ = Real.sqrt ((1 - u) ^ 2 * ((1 + u) / (1 - u))) :=
              (Real.sqrt_mul (sq_nonneg (1 - u)) _).symm
        _ = Real.sqrt (1 - u ^ 2) := by
              congr 1; field_simp [ne_of_gt hm]; ring
    linarith
  have htr_eq : Matrix.trace (sourceX0 u t * scaleOp u) =
      ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      sourceX0, scaleOp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, mul_zero, add_zero, zero_add]
    have hr : ((1 + u) / 2) * Real.sqrt ((1 - u) / (1 + u)) +
        ((1 - u) / 2) * Real.sqrt ((1 + u) / (1 - u)) = Real.sqrt (1 - u ^ 2) := by
      linarith
    exact_mod_cast hr
  rw [htr_eq, Complex.ofReal_re]

/-! ## 4. Exact Commutation Criterion & Arbitrarily Small Coherence Perturbation -/

lemma source_commutator_apply_01 (u t : ℝ) :
    (sourceX0 u t * sourceX1 u t - sourceX1 u t * sourceX0 u t) 0 1 = ((u * t : ℝ) : ℂ) := by
  simp only [sourceX0, sourceX1, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hr : (((1 + u) / 2) * (t / 2) + (t / 2) * ((1 + u) / 2)) -
      (((1 - u) / 2) * (t / 2) + (t / 2) * ((1 - u) / 2)) = u * t := by ring
  exact_mod_cast hr

/-- Theorem (Part ③a): For `u ∈ (0, 1)`, `X_0(u, t)` and `X_1(u, t)` commute if and only if `t = 0`. -/
theorem coherentSource_commute_iff {u : ℝ} (hu0 : 0 < u) (t : ℝ) :
    sourceX0 u t * sourceX1 u t = sourceX1 u t * sourceX0 u t ↔ t = 0 := by
  constructor
  · intro hcomm
    have hsub : sourceX0 u t * sourceX1 u t - sourceX1 u t * sourceX0 u t = 0 :=
      sub_eq_zero.mpr hcomm
    have h01 := congrFun (congrFun hsub 0) 1
    rw [source_commutator_apply_01] at h01
    simp only [Matrix.zero_apply] at h01
    have hut : u * t = 0 := by exact_mod_cast h01
    exact (mul_eq_zero.mp hut).resolve_left (ne_of_gt hu0)
  · intro ht
    subst ht
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [sourceX0, sourceX1, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
      norm_cast
      ring

/-- Squared Hilbert-Schmidt (Frobenius) distance `Re Tr((A - B)ᴴ (A - B))` between matrices. -/
def frobDistSq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (Matrix.trace ((A - B)ᴴ * (A - B))).re

/-- Theorem (Part ③b): The Frobenius distance squared between each coherent state `X_i(u, t)`
    and its commuting benchmark `X_i(u, 0)` is **exactly `t² / 2`**, hence vanishes as `t ↓ 0`. -/
theorem coherentSource_frobDistSq_to_commuting (u t : ℝ) :
    frobDistSq (sourceX0 u t) (sourceX0 u 0) = t ^ 2 / 2 ∧
    frobDistSq (sourceX1 u t) (sourceX1 u 0) = t ^ 2 / 2 := by
  constructor
  · simp [frobDistSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      sourceX0, map_ofNat, Complex.mul_re]
    ring
  · simp [frobDistSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      sourceX1, map_ofNat, Complex.mul_re]
    ring

/-- Arbitrarily trace-close strictly non-commuting iso-fidelity witness theorem:
    For any `u ∈ (0, 1)` and any tolerance `ε > 0`, there exists `t > 0` such that
    `(X_0(u, t), X_1(u, t))` is a faithful non-commuting quantum experiment having the exact
    same quantum fidelity `√(1 - u²)` as the commuting benchmark `(X_0(u, 0), X_1(u, 0))`,
    while satisfying `frobDistSq (X_i(u, t)) (X_i(u, 0)) < ε²` for both `i = 0, 1`. -/
theorem exists_arbitrarily_close_noncommuting_isofidelity_source
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < Real.sqrt (1 - u ^ 2) ∧
      IsFaithfulExperiment (coherentSourceExp u t) ∧
      sourceX0 u t * sourceX1 u t ≠ sourceX1 u t * sourceX0 u t ∧
      HasQuantumFidelity (sourceX0 u t) (sourceX1 u t) (Real.sqrt (1 - u ^ 2)) ∧
      HasQuantumFidelity (sourceX0 u 0) (sourceX1 u 0) (Real.sqrt (1 - u ^ 2)) ∧
      frobDistSq (sourceX0 u t) (sourceX0 u 0) < ε ^ 2 ∧
      frobDistSq (sourceX1 u t) (sourceX1 u 0) < ε ^ 2 := by
  have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith
  have hrad_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u_pos
  let t := min (Real.sqrt (1 - u ^ 2) / 2) ε
  have ht_pos : 0 < t := lt_min (half_pos hrad_pos) hε
  have ht_lt : t < Real.sqrt (1 - u ^ 2) :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrad_pos)
  have ht_le_ε : t ≤ ε := min_le_right _ _
  refine ⟨t, ht_pos, ht_lt,
    coherentSource_isFaithful hu0 hu1 (le_of_lt ht_pos) ht_lt,
    fun hc => ne_of_gt ht_pos ((coherentSource_commute_iff hu0 t).mp hc),
    coherentSource_isoFidelity hu0 hu1 (le_of_lt ht_pos) ht_lt,
    coherentSource_isoFidelity hu0 hu1 le_rfl hrad_pos, ?_, ?_⟩
  · rw [(coherentSource_frobDistSq_to_commuting u t).1]
    have htsq : t ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith) ht_le_ε
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
    linarith
  · rw [(coherentSource_frobDistSq_to_commuting u t).2]
    have htsq : t ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith) ht_le_ε
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
    linarith

/-! ### Concrete Non-Vacuity Witness (`u = 3/5, t = 2/5, F = 4/5`) -/

theorem coherentSource_witness_3_5 :
    IsFaithfulExperiment (coherentSourceExp (3 / 5) (2 / 5)) ∧
    sourceX0 (3 / 5) (2 / 5) * sourceX1 (3 / 5) (2 / 5) ≠
      sourceX1 (3 / 5) (2 / 5) * sourceX0 (3 / 5) (2 / 5) ∧
    HasQuantumFidelity (sourceX0 (3 / 5) (2 / 5)) (sourceX1 (3 / 5) (2 / 5)) (4 / 5) := by
  have hsqrt : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    have h1 : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have ht : (2 / 5 : ℝ) < Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) := by rw [hsqrt]; norm_num
  refine ⟨coherentSource_isFaithful (by norm_num) (by norm_num) (by norm_num) ht, ?_, ?_⟩
  · intro hc
    have h0 := (coherentSource_commute_iff (by norm_num : (0 : ℝ) < 3 / 5) (2 / 5)).mp hc
    norm_num at h0
  · rw [← hsqrt]
    exact coherentSource_isoFidelity (by norm_num) (by norm_num) (by norm_num) ht

end QuantumUnified.CoherenceJump
