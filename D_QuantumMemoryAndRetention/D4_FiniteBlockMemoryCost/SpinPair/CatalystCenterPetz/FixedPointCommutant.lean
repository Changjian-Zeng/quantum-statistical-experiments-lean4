module

public import CatalystCenterPetz.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Invariant Subspace Reducibility and Heisenberg Fixed-Point Commutant (`FixedPointCommutant.lean`)

This module formalizes the operator-algebraic fixed-point and commutant theory for finite-Kraus
Completely Positive Trace-Preserving (`CPTPMap d d`) quantum channels:

1. **Zero-Trace Positivity Lemmas & Partial Traces**:
   - Strictly positive definite faithfulness (`eq_zero_of_isPD_trace_conjTranspose_mul_le_zero`,
     `eq_zero_of_isPSD_trace_re_zero`, `mulVec_eq_zero_of_isPSD_vecQuad_re_zero`);
   - Explicit finite-Kraus partial-trace channels `partialTraceLeftCPTP` and
     `partialTraceRightCPTP`, together with state-appending channels `prependStateCPTP` and
     induced marginal catalyst channels `inducedCatalystChannel` whose Kraus linear span for any
     faithful input state `A ≻ 0` equals the fixed system-slice span of the joint channel.
2. **Theorem A (Invariant Subspace Sum-of-Squares & Automatic Reducibility)**:
   - For any orthogonal projection `P` (`Pᴴ = P`, `P * P = P`) whose range is invariant under
     all Kraus operators (`∀ α, (1 - P) * U.K α * P = 0`), we prove the exact operator identity:
     `U.dualApply P - P = ∑ α, (1 - P) * (U.K α)ᴴ * P * (U.K α) * (1 - P)`,
     establishing `P ≼ₗ U.dualApply P`;
   - Whenever `U` admits a strictly positive definite fixed point (`IsPD ρ`, `U.apply ρ = ρ`),
     or a family `{U_i}` sharing a common Kraus linear span fixes PSD operators `{K_i}` of jointly
     full support (`IsPD (∑ i, K i)`), every invariant orthogonal projection automatically
     reduces every Kraus operator (`∀ α, P * U.K α = U.K α * P`).
3. **Theorem B (Heisenberg Multiplicative Domain & Fixed-Point Commutant Theorem)**:
   - For every matrix `Z ∈ M_d(ℂ)`, we prove the exact sum-of-squares identity:
     `∑ α, (Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z) =
        U.dualApply (Zᴴ * Z) - U.dualApply (Zᴴ) * Z - Zᴴ * U.dualApply Z + Zᴴ * Z`;
   - When `U.dualApply Z = Z`, this simplifies to `U.dualApply (Zᴴ * Z) - Zᴴ * Z ≽ 0`;
   - In the presence of a strictly positive definite fixed state `ρ ≻ 0` (`U.apply ρ = ρ`),
     `U.dualApply Z = Z ↔ ∀ α, Z * U.K α = U.K α * Z`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace CatalystCenterPetz

open Matrix BigOperators
open scoped ComplexConjugate

/-! ## 1. Orthogonal Projections and Zero-Trace Positivity Lemmas -/

/-- Orthogonal projection on `ℂ^d`: Hermitian and idempotent (`Pᴴ = P` and `P * P = P`). -/
def IsOrthProj {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

lemma isOrthProj_zero (d : ℕ) : IsOrthProj (0 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨isHermitian_zero, by simp⟩

lemma isOrthProj_one (d : ℕ) : IsOrthProj (1 : Matrix (Fin d) (Fin d) ℂ) :=
  ⟨isHermitian_one, by simp⟩

lemma IsOrthProj.sub_one {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P) :
    IsOrthProj (1 - P) := by
  refine ⟨isHermitian_one.sub hP.1, ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, hP.2]
  abel

lemma IsOrthProj.isPSD {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P) :
    IsPSD P := by
  have hfac : P = P * Pᴴ := by rw [hP.1.eq, hP.2]
  rw [hfac]
  exact isPSD_mul_conjTranspose P

/-- Elementary quadratic-form proof that a PSD matrix with vanishing real trace is zero. -/
lemma eq_zero_of_isPSD_trace_re_zero {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℂ}
    (hQ : IsPSD Q) (htr : (Matrix.trace Q).re = 0) : Q = 0 := by
  have hdiag_re : ∀ i : Fin d, (Q i i).re = 0 := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum] at htr
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hQ.diag_re_nonneg k)).mp htr i
      (Finset.mem_univ i)
  have hdiag : ∀ i : Fin d, Q i i = 0 := by
    intro i
    apply Complex.ext
    · simp [hdiag_re i]
    · simp [isHermitian_diag_im_zero hQ.1 i]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · let c : ℂ := -star (Q i j)
    let v : Fin d → ℂ := Pi.single i 1 + c • Pi.single j 1
    have hv := hQ.2 v
    have hmul_single : ∀ k : Fin d, Q *ᵥ Pi.single k (1 : ℂ) = fun r => Q r k := by
      intro k; ext r
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have hdot_single_left : ∀ (k : Fin d) (w : Fin d → ℂ),
        star (Pi.single k (1 : ℂ)) ⬝ᵥ w = w k := by
      intro k w
      simp only [dotProduct, Pi.star_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have hq : vecQuad Q v =
        Q i i + star c * Q j i + c * Q i j + (star c * c) * Q j j := by
      dsimp [v, vecQuad]
      rw [mulVec_add, mulVec_smul, star_add, star_smul,
        add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        hmul_single i, hmul_single j,
        hdot_single_left i, hdot_single_left i, hdot_single_left j, hdot_single_left j]
      simp only [smul_eq_mul, RCLike.star_def]
      ring
    have hji : Q j i = star (Q i j) := by
      have h := congrFun (congrFun hQ.1.eq j) i
      simpa [conjTranspose_apply] using h.symm
    have hval : vecQuad Q v = -((2 : ℝ) * Complex.normSq (Q i j) : ℂ) := by
      rw [hq, hdiag i, hdiag j, hji]
      simp only [c, RCLike.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply,
        neg_mul, mul_neg, mul_zero, add_zero, zero_add]
      rw [mul_comm ((starRingEnd ℂ) (Q i j)) (Q i j), Complex.mul_conj]
      push_cast
      ring
    rw [hval] at hv
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hv
    have hle : Complex.normSq (Q i j) ≤ 0 := by linarith
    simpa using Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))

/-- If `Q ≽ 0` and `Re (uᴴ Q u) = 0`, then `Q *ᵥ u = 0`. -/
lemma mulVec_eq_zero_of_isPSD_vecQuad_re_zero {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℂ}
    (hQ : IsPSD Q) {u : Fin d → ℂ} (hu : (vecQuad Q u).re = 0) : Q *ᵥ u = 0 := by
  by_contra hQu
  let z : Fin d → ℂ := Q *ᵥ u
  let Nz : ℝ := ∑ k : Fin d, Complex.normSq (z k)
  have hNz_pos : 0 < Nz := by
    have ⟨k₀, hk₀⟩ : ∃ k : Fin d, z k ≠ 0 := Function.ne_iff.mp hQu
    exact Finset.sum_pos' (fun k _ => Complex.normSq_nonneg (z k))
      ⟨k₀, Finset.mem_univ k₀, Complex.normSq_pos.mpr hk₀⟩
  let Mz : ℝ := (vecQuad Q z).re
  have hMz_nonneg : 0 ≤ Mz := hQ.2 z
  let t : ℝ := -(Nz / (Mz + 1))
  have hdenom_pos : 0 < Mz + 1 := by linarith
  have hdenom_ne : Mz + 1 ≠ 0 := ne_of_gt hdenom_pos
  have ht_ineq := hQ.2 (u + (t : ℂ) • z)
  have hzz : star z ⬝ᵥ z = (Nz : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Nz, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj]
  have huz : star u ⬝ᵥ (Q *ᵥ z) = (Nz : ℂ) := by
    have hstar : star u ᵥ* Q = star (Qᴴ *ᵥ u) := by
      ext j
      simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [dotProduct_mulVec, hstar, hQ.1.eq]
    exact hzz
  have hexpand : (vecQuad Q (u + (t : ℂ) • z)).re = 2 * t * Nz + t ^ 2 * Mz := by
    unfold vecQuad
    rw [mulVec_add, mulVec_smul, star_add, star_smul,
      add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    have hzu : star z ⬝ᵥ (Q *ᵥ u) = (Nz : ℂ) := hzz
    have huu_re : (star u ⬝ᵥ (Q *ᵥ u)).re = 0 := hu
    have hzz_re : (star z ⬝ᵥ (Q *ᵥ z)).re = Mz := rfl
    rw [huz, hzu]
    simp only [RCLike.star_def, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, huu_re, hzz_re]
    ring
  rw [hexpand] at ht_ineq
  have hneg : 2 * t * Nz + t ^ 2 * Mz < 0 := by
    have hcalc : 2 * t * Nz + t ^ 2 * Mz = -(Nz ^ 2 * (Mz + 2) / (Mz + 1) ^ 2) := by
      dsimp [t]
      field_simp [hdenom_ne]
      ring
    rw [hcalc]
    have hnum_pos : 0 < Nz ^ 2 * (Mz + 2) := by positivity
    have hden2_pos : 0 < (Mz + 1) ^ 2 := by positivity
    linarith [div_pos hnum_pos hden2_pos]
  linarith

/-- Faithfulness of strictly positive definite states: if `ρ ≻ 0` and `Re Tr(ρ * Mᴴ * M) ≤ 0`,
    then `M = 0`. -/
lemma eq_zero_of_isPD_trace_conjTranspose_mul_le_zero {d₁ d₂ : ℕ}
    {ρ : Matrix (Fin d₁) (Fin d₁) ℂ} (hρ : IsPD ρ)
    {M : Matrix (Fin d₂) (Fin d₁) ℂ}
    (htr : (Matrix.trace (ρ * (Mᴴ * M))).re ≤ 0) : M = 0 := by
  have hcyc : Matrix.trace (ρ * (Mᴴ * M)) = Matrix.trace (M * ρ * Mᴴ) := by
    calc
      Matrix.trace (ρ * (Mᴴ * M)) = Matrix.trace ((ρ * Mᴴ) * M) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (M * (ρ * Mᴴ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (M * ρ * Mᴴ) := by simp [Matrix.mul_assoc]
  have hsum : (Matrix.trace (M * ρ * Mᴴ)).re =
      ∑ j : Fin d₂, (vecQuad ρ (Mᴴ *ᵥ Pi.single j 1)).re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← vecQuad_stdBasis (M * ρ * Mᴴ) j, vecQuad_conj]
  rw [hcyc, hsum] at htr
  have hnonneg : ∀ j : Fin d₂, 0 ≤ (vecQuad ρ (Mᴴ *ᵥ Pi.single j 1)).re :=
    fun j => hρ.isPSD.2 _
  have hall0 : ∀ j : Fin d₂, Mᴴ *ᵥ Pi.single j 1 = 0 := by
    intro j
    by_contra hj_ne
    have hpos := hρ.2 _ hj_ne
    have hsum_pos : 0 < ∑ k : Fin d₂, (vecQuad ρ (Mᴴ *ᵥ Pi.single k 1)).re :=
      Finset.sum_pos' (fun k _ => hnonneg k) ⟨j, Finset.mem_univ j, hpos⟩
    linarith
  have hMH0 : Mᴴ = 0 := by
    ext i j
    have hij := congrFun (hall0 j) i
    simp only [mulVec, dotProduct, Pi.zero_apply] at hij
    rw [Finset.sum_eq_single j] at hij
    · simpa using hij
    · intro x _ hxj; simp [Pi.single_eq_of_ne hxj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have h := congrArg Matrix.conjTranspose hMH0
  simpa using h

/-- If `ρ ≻ 0` and `Q ≽ 0` satisfies `Re Tr(ρ * Q) ≤ 0`, then `Q = 0`. -/
lemma eq_zero_of_isPD_isPSD_trace_mul_le_zero {d : ℕ}
    {ρ Q : Matrix (Fin d) (Fin d) ℂ} (hρ : IsPD ρ) (hQ : IsPSD Q)
    (htr : (Matrix.trace (ρ * Q)).re ≤ 0) : Q = 0 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hQ.1.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hQ.1.eigenvectorUnitary.2
  have hspec : Q = U * Matrix.diagonal (fun i => (hQ.1.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hQ.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hev_nonneg : ∀ i : Fin d, 0 ≤ hQ.1.eigenvalues i := by
    intro i
    let v : Fin d → ℂ := U *ᵥ Pi.single i 1
    have hv := hQ.2 v
    have hUv : Uᴴ *ᵥ v = Pi.single i 1 := by
      dsimp [v]; rw [mulVec_mulVec, hU, one_mulVec]
    have hqv : vecQuad Q v = (hQ.1.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [vecQuad_conj, hUv, vecQuad_stdBasis, diagonal_apply_eq]
    rw [hqv, Complex.ofReal_re] at hv
    exact hv
  let S : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hQ.1.eigenvalues i) : ℝ) : ℂ)) * Uᴴ
  have hSHS : Sᴴ * S = Q := by
    dsimp [S]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
    have hdiag_star : (star fun i : Fin d => ((Real.sqrt (hQ.1.eigenvalues i) : ℝ) : ℂ)) =
        fun i : Fin d => ((Real.sqrt (hQ.1.eigenvalues i) : ℝ) : ℂ) := by
      ext i; simp [RCLike.star_def]
    rw [hdiag_star]
    conv_rhs => rw [hspec]
    calc
      U * Matrix.diagonal (fun i => ((Real.sqrt (hQ.1.eigenvalues i) : ℝ) : ℂ)) *
          (Matrix.diagonal (fun i => ((Real.sqrt (hQ.1.eigenvalues i) : ℝ) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun i => ((Real.sqrt (hQ.1.eigenvalues i) : ℝ) : ℂ)) *
              Matrix.diagonal (fun i => ((Real.sqrt (hQ.1.eigenvalues i) : ℝ) : ℂ))) * Uᴴ := by
            rw [← Matrix.mul_assoc, Matrix.mul_assoc U]
      _ = U * Matrix.diagonal (fun i => (hQ.1.eigenvalues i : ℂ)) * Uᴴ := by
            rw [diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              simp only [diagonal_apply_eq, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (hev_nonneg i)]
            · simp [diagonal_apply_ne _ hij]
  rw [← hSHS] at htr ⊢
  have hS0 : S = 0 := eq_zero_of_isPD_trace_conjTranspose_mul_le_zero hρ htr
  simp [hS0]

/-! ## 2. Heisenberg Adjoint Channel Properties -/

lemma CPTPMap.dualApply_zero {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) :
    Φ.dualApply 0 = 0 := by
  simp [CPTPMap.dualApply]

lemma CPTPMap.dualApply_add {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Φ.dualApply (A + B) = Φ.dualApply A + Φ.dualApply B := by
  simp only [CPTPMap.dualApply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma CPTPMap.dualApply_sub {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Φ.dualApply (A - B) = Φ.dualApply A - Φ.dualApply B := by
  simp only [CPTPMap.dualApply, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma CPTPMap.dualApply_smul {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (c : ℂ) (A : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Φ.dualApply (c • A) = c • Φ.dualApply A := by
  simp only [CPTPMap.dualApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma CPTPMap.dualApply_conjTranspose {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂)
    (A : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (Φ.dualApply A)ᴴ = Φ.dualApply (Aᴴ) := by
  simp only [CPTPMap.dualApply, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-! ## 3. Theorem A: Invariant Subspace Sum-of-Squares & Automatic Reducibility -/

/-- **Theorem A1 (Invariant Projection Sum-of-Squares Identity)**:
    If `P` is an orthogonal projection (`Pᴴ = P`, `P² = P`) whose range is invariant under every
    Kraus operator of `U : CPTPMap d d` (`∀ α, (1 - P) * U.K α * P = 0`), then
    `U*(P) - P = ∑ α, (1 - P) * (U.K α)ᴴ * P * (U.K α) * (1 - P)`. -/
theorem invariant_proj_dual_sub_eq_sum_sq {d : ℕ} (U : CPTPMap d d)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P)
    (hinv : ∀ α : Fin U.r, (1 - P) * (U.K α) * P = 0) :
    U.dualApply P - P =
      ∑ α : Fin U.r, (1 - P) * (U.K α)ᴴ * P * (U.K α) * (1 - P) := by
  have hNP : ∀ α : Fin U.r, (U.K α) * P = P * (U.K α) * P := by
    intro α
    have h := hinv α
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at h
    exact h
  have hPNH : ∀ α : Fin U.r, P * (U.K α)ᴴ = P * (U.K α)ᴴ * P := by
    intro α
    have h := congrArg Matrix.conjTranspose (hNP α)
    simp only [conjTranspose_mul, hP.1.eq, Matrix.mul_assoc] at h ⊢
    exact h
  have hterm : ∀ α : Fin U.r,
      (1 - P) * (U.K α)ᴴ * P * (U.K α) * (1 - P) =
        (U.K α)ᴴ * P * (U.K α) - P * ((U.K α)ᴴ * (U.K α)) -
          ((U.K α)ᴴ * (U.K α)) * P + P * ((U.K α)ᴴ * (U.K α)) * P := by
    intro α
    have hL : (1 - P) * (U.K α)ᴴ * P = (U.K α)ᴴ * P - P * (U.K α)ᴴ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, ← hPNH α]
    have hR : P * (U.K α) * (1 - P) = P * (U.K α) - (U.K α) * P := by
      rw [Matrix.mul_sub, Matrix.mul_one, hNP α]
    have hfac : (1 - P) * (U.K α)ᴴ * P * (U.K α) * (1 - P) =
        ((1 - P) * (U.K α)ᴴ * P) * (P * (U.K α) * (1 - P)) := by
      calc
        (1 - P) * (U.K α)ᴴ * P * (U.K α) * (1 - P)
            = (1 - P) * (U.K α)ᴴ * (P * P) * (U.K α) * (1 - P) := by rw [hP.2]
        _ = ((1 - P) * (U.K α)ᴴ * P) * (P * (U.K α) * (1 - P)) := by simp [Matrix.mul_assoc]
    rw [hfac, hL, hR, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : ((U.K α)ᴴ * P) * (P * (U.K α)) = (U.K α)ᴴ * P * (U.K α) := by
      calc
        ((U.K α)ᴴ * P) * (P * (U.K α)) = (U.K α)ᴴ * (P * P) * (U.K α) := by
          simp [Matrix.mul_assoc]
        _ = (U.K α)ᴴ * P * (U.K α) := by rw [hP.2]
    have h2 : ((U.K α)ᴴ * P) * ((U.K α) * P) = ((U.K α)ᴴ * (U.K α)) * P := by
      calc
        ((U.K α)ᴴ * P) * ((U.K α) * P) = (U.K α)ᴴ * (P * (U.K α) * P) := by
          simp [Matrix.mul_assoc]
        _ = ((U.K α)ᴴ * (U.K α)) * P := by rw [← hNP α]; simp [Matrix.mul_assoc]
    have h3 : (P * (U.K α)ᴴ) * (P * (U.K α)) = P * ((U.K α)ᴴ * (U.K α)) := by
      calc
        (P * (U.K α)ᴴ) * (P * (U.K α)) = (P * (U.K α)ᴴ * P) * (U.K α) := by
          simp [Matrix.mul_assoc]
        _ = P * ((U.K α)ᴴ * (U.K α)) := by rw [← hPNH α]; simp [Matrix.mul_assoc]
    have h4 : (P * (U.K α)ᴴ) * ((U.K α) * P) = P * ((U.K α)ᴴ * (U.K α)) * P := by
      simp [Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ α : Fin U.r, P * ((U.K α)ᴴ * U.K α)) = P := by
    rw [← Matrix.mul_sum, U.trace_preserving, Matrix.mul_one]
  have hs2 : (∑ α : Fin U.r, ((U.K α)ᴴ * U.K α) * P) = P := by
    rw [← Matrix.sum_mul, U.trace_preserving, Matrix.one_mul]
  have hs3 : (∑ α : Fin U.r, P * ((U.K α)ᴴ * U.K α) * P) = P := by
    have h : (∑ α : Fin U.r, P * ((U.K α)ᴴ * U.K α) * P) =
        P * (∑ α : Fin U.r, (U.K α)ᴴ * U.K α) * P := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [h, U.trace_preserving, Matrix.mul_one, hP.2]
  change U.dualApply P - P =
    U.dualApply P - (∑ α : Fin U.r, P * ((U.K α)ᴴ * U.K α)) -
      (∑ α : Fin U.r, ((U.K α)ᴴ * U.K α) * P) +
      (∑ α : Fin U.r, P * ((U.K α)ᴴ * U.K α) * P)
  rw [hs1, hs2, hs3]
  abel

/-- Explicit `Mᴴ * M` factorization of each summand in Theorem A1. -/
lemma invariant_proj_summand_eq_conjTranspose_mul {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P)
    (N : Matrix (Fin d) (Fin d) ℂ) :
    (1 - P) * Nᴴ * P * N * (1 - P) = (P * N * (1 - P))ᴴ * (P * N * (1 - P)) := by
  have h1P : (1 - P)ᴴ = 1 - P := (hP.sub_one).1.eq
  rw [conjTranspose_mul, conjTranspose_mul, h1P, hP.1.eq]
  calc
    (1 - P) * Nᴴ * P * N * (1 - P)
        = (1 - P) * Nᴴ * (P * P) * N * (1 - P) := by rw [hP.2]
    _ = ((1 - P) * (Nᴴ * P)) * (P * N * (1 - P)) := by simp [Matrix.mul_assoc]

/-- Subharmonicity of invariant orthogonal projections: `P ≼ₗ U*(P)`. -/
theorem invariant_proj_loewner_le_dualApply {d : ℕ} (U : CPTPMap d d)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P)
    (hinv : ∀ α : Fin U.r, (1 - P) * (U.K α) * P = 0) :
    P ≼ₗ U.dualApply P := by
  rw [LoewnerLE, invariant_proj_dual_sub_eq_sum_sq U hP hinv]
  refine isPSD_sum Finset.univ _ fun α _ => ?_
  rw [invariant_proj_summand_eq_conjTranspose_mul hP (U.K α)]
  exact isPSD_conjTranspose_mul _

/-- **Theorem A2 (Single-Channel Faithful Fixed-State Automatic Reducibility)**:
    If `U` admits a strictly positive definite fixed operator `ρ ≻ 0` (`U.apply ρ = ρ`), then any
    orthogonal projection `P` invariant under all Kraus operators of `U` satisfies
    `(1 - P) * (U.K α)ᴴ * P = 0` and commutes with all Kraus operators (`P * U.K α = U.K α * P`). -/
theorem invariant_proj_commutes_of_faithful_fixed_state {d : ℕ} (U : CPTPMap d d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsPD ρ) (hfix : U.apply ρ = ρ)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P)
    (hinv : ∀ α : Fin U.r, (1 - P) * (U.K α) * P = 0) :
    (∀ α : Fin U.r, (1 - P) * (U.K α)ᴴ * P = 0) ∧
    (∀ α : Fin U.r, P * (U.K α) = (U.K α) * P) := by
  have htr0 : Matrix.trace (ρ * (U.dualApply P - P)) = 0 := by
    rw [Matrix.mul_sub, trace_sub, ← U.trace_apply_mul ρ P, hfix, sub_self]
  have hdiff_psd : IsPSD (U.dualApply P - P) := invariant_proj_loewner_le_dualApply U hP hinv
  have hdiff0 : U.dualApply P - P = 0 :=
    eq_zero_of_isPD_isPSD_trace_mul_le_zero hρ hdiff_psd (by rw [htr0, Complex.zero_re])
  rw [invariant_proj_dual_sub_eq_sum_sq U hP hinv] at hdiff0
  have hPN1P_zero : ∀ α : Fin U.r, P * (U.K α) * (1 - P) = 0 := by
    intro α
    have hsum_tr : (∑ β : Fin U.r,
        (Matrix.trace ((P * (U.K β) * (1 - P))ᴴ * (P * (U.K β) * (1 - P)))).re) = 0 := by
      have h1 := congrArg (fun M => (Matrix.trace M).re) hdiff0
      simp only [trace_sum, Complex.re_sum, trace_zero, Complex.zero_re] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [invariant_proj_summand_eq_conjTranspose_mul hP (U.K β)]
    have hα_tr0 : (Matrix.trace ((P * (U.K α) * (1 - P))ᴴ * (P * (U.K α) * (1 - P)))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun β _ =>
        (isPSD_conjTranspose_mul _).trace_re_nonneg)).mp hsum_tr α (Finset.mem_univ α)
    exact eq_zero_of_isPD_trace_conjTranspose_mul_le_zero (isPD_one d)
      (by rw [Matrix.one_mul, hα_tr0])
  refine ⟨fun α => ?_, fun α => ?_⟩
  · have h := congrArg Matrix.conjTranspose (hPN1P_zero α)
    rw [conjTranspose_mul, conjTranspose_mul, (hP.sub_one).1.eq, hP.1.eq, conjTranspose_zero] at h
    simpa [Matrix.mul_assoc] using h
  · have h1 := hinv α
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at h1
    have h2 := hPN1P_zero α
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h2
    exact h2.trans h1.symm

/-- **Theorem A3 (Multi-Hypothesis Joint Full-Support Automatic Reducibility)**:
    Let `{U_i}_{i ∈ Fin h}` be CPTP channels fixing PSD operators `{K_i}_{i ∈ Fin h}` whose sum
    is strictly positive definite (`IsPD (∑ i, K i)`), and suppose every `U_i`'s Kraus operators
    generate the exact same `ℂ`-linear subspace `Submodule.span ℂ (Set.range M)`.
    Then any orthogonal projection `P` invariant under `{M_ν}` (`∀ ν, (1 - P) * M ν * P = 0`)
    commutes with all generators `M_ν` and all Kraus operators `U_i.K α`. -/
theorem joint_invariant_proj_commutes_of_common_span_and_full_support
    {h d : ℕ} {ι : Type*}
    (U : Fin h → CPTPMap d d)
    (K : Fin h → Matrix (Fin d) (Fin d) ℂ)
    (hK_psd : ∀ i : Fin h, IsPSD (K i))
    (hK_fix : ∀ i : Fin h, (U i).apply (K i) = K i)
    (hK_full : IsPD (∑ i : Fin h, K i))
    (M : ι → Matrix (Fin d) (Fin d) ℂ)
    (hspan : ∀ i : Fin h,
      Submodule.span ℂ (Set.range (U i).K) = Submodule.span ℂ (Set.range M))
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : IsOrthProj P)
    (hinv : ∀ ν : ι, (1 - P) * M ν * P = 0) :
    (∀ ν : ι, P * M ν = M ν * P) ∧
    (∀ (i : Fin h) (α : Fin (U i).r), P * (U i).K α = (U i).K α * P) := by
  have hinv_span : ∀ X ∈ Submodule.span ℂ (Set.range M), (1 - P) * X * P = 0 := by
    intro X hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨ν, rfl⟩; exact hinv ν
    · simp
    · intro A B _ _ hA hB
      rw [Matrix.mul_add, Matrix.add_mul, hA, hB, add_zero]
    · intro c A _ hA
      rw [Matrix.mul_smul, Matrix.smul_mul, hA, smul_zero]
  have hinv_U : ∀ (i : Fin h) (α : Fin (U i).r), (1 - P) * (U i).K α * P = 0 := by
    intro i α
    apply hinv_span
    rw [← hspan i]
    exact Submodule.subset_span ⟨α, rfl⟩
  have hquad_zero_U : ∀ (i : Fin h) (α : Fin (U i).r) (w : Fin d → ℂ),
      (vecQuad (K i) ((P * (U i).K α * (1 - P))ᴴ *ᵥ w)).re = 0 := by
    intro i α w
    let B : Fin (U i).r → Matrix (Fin d) (Fin d) ℂ := fun β => P * (U i).K β * (1 - P)
    have htr_i : Matrix.trace (K i * ((U i).dualApply P - P)) = 0 := by
      rw [Matrix.mul_sub, trace_sub, ← (U i).trace_apply_mul (K i) P, hK_fix i, sub_self]
    rw [invariant_proj_dual_sub_eq_sum_sq (U i) hP (hinv_U i)] at htr_i
    have hsum_zero : (∑ β : Fin (U i).r,
        (Matrix.trace ((B β) * K i * (B β)ᴴ)).re) = 0 := by
      have hre := congrArg Complex.re htr_i
      rw [Matrix.mul_sum, trace_sum, Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [invariant_proj_summand_eq_conjTranspose_mul hP ((U i).K β)]
      dsimp [B]
      congr 1
      calc
        Matrix.trace (B β * K i * (B β)ᴴ)
            = Matrix.trace ((K i * (B β)ᴴ) * B β) := by
              rw [Matrix.mul_assoc]; exact Matrix.trace_mul_comm _ _
        _ = Matrix.trace (K i * ((B β)ᴴ * B β)) := by simp [Matrix.mul_assoc]
    have hβ_tr0 : (Matrix.trace ((B α) * K i * (B α)ᴴ)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun β _ =>
        ((hK_psd i).conj (B β)).trace_re_nonneg)).mp hsum_zero α (Finset.mem_univ α)
    have hBK0 : (B α) * K i * (B α)ᴴ = 0 :=
      eq_zero_of_isPSD_trace_re_zero ((hK_psd i).conj (B α)) hβ_tr0
    have hqw := congrArg (fun Q => (vecQuad Q w).re) hBK0
    rw [vecQuad_conj, vecQuad_zero, Complex.zero_re] at hqw
    exact hqw
  have hK_mulVec_span : ∀ (i : Fin h) (w : Fin d → ℂ)
      {X : Matrix (Fin d) (Fin d) ℂ}, X ∈ Submodule.span ℂ (Set.range M) →
      K i *ᵥ ((P * X * (1 - P))ᴴ *ᵥ w) = 0 := by
    intro i w X hX
    rw [← hspan i] at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨α, rfl⟩
      exact mulVec_eq_zero_of_isPSD_vecQuad_re_zero (hK_psd i) (hquad_zero_U i α w)
    · simp
    · intro A B _ _ hA hB
      have hadd : (P * (A + B) * (1 - P))ᴴ = (P * A * (1 - P))ᴴ + (P * B * (1 - P))ᴴ := by
        rw [Matrix.mul_add, Matrix.add_mul, conjTranspose_add]
      rw [hadd, add_mulVec, mulVec_add, hA, hB, add_zero]
    · intro c A _ hA
      have hsmul : (P * (c • A) * (1 - P))ᴴ = star c • (P * A * (1 - P))ᴴ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, conjTranspose_smul]
      rw [hsmul, smul_mulVec, mulVec_smul, hA, smul_zero]
  have hPM1P_zero : ∀ X ∈ Submodule.span ℂ (Set.range M), P * X * (1 - P) = 0 := by
    intro X hX
    have hw_zero : ∀ w : Fin d → ℂ, (P * X * (1 - P))ᴴ *ᵥ w = 0 := by
      intro w
      let u : Fin d → ℂ := (P * X * (1 - P))ᴴ *ᵥ w
      have hsum_q : (vecQuad (∑ i : Fin h, K i) u).re = 0 := by
        rw [vecQuad_sum, Complex.re_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        unfold vecQuad
        rw [hK_mulVec_span i w hX, dotProduct_zero, Complex.zero_re]
      by_contra hu_ne
      linarith [hK_full.2 u hu_ne]
    have hH0 : (P * X * (1 - P))ᴴ = 0 := by
      ext a b
      have hab := congrFun (hw_zero (Pi.single b 1)) a
      simp only [mulVec, dotProduct, Pi.zero_apply] at hab
      rw [Finset.sum_eq_single b] at hab
      · simpa using hab
      · intro y _ hyb; simp [Pi.single_eq_of_ne hyb]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    have h := congrArg Matrix.conjTranspose hH0
    simpa using h
  have hcomm_span : ∀ X ∈ Submodule.span ℂ (Set.range M), P * X = X * P := by
    intro X hX
    have h1 := hinv_span X hX
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero] at h1
    have h2 := hPM1P_zero X hX
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h2
    exact h2.trans h1.symm
  refine ⟨fun ν => hcomm_span (M ν) (Submodule.subset_span ⟨ν, rfl⟩), fun i α => ?_⟩
  apply hcomm_span
  rw [← hspan i]
  exact Submodule.subset_span ⟨α, rfl⟩

/-! ## 4. Theorem B: Heisenberg Multiplicative Domain & Fixed-Point Commutant -/

/-- **Theorem B1 (General Heisenberg Sum-of-Squares Defect Identity)**:
    For ANY `U : CPTPMap d d` and ANY `Z ∈ M_d(ℂ)`,
    `∑ α, (Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z) =
       U.dualApply (Zᴴ * Z) - U.dualApply (Zᴴ) * Z - Zᴴ * U.dualApply Z + Zᴴ * Z`. -/
theorem dual_multiplicative_defect_sum_sq {d : ℕ} (U : CPTPMap d d)
    (Z : Matrix (Fin d) (Fin d) ℂ) :
    (∑ α : Fin U.r, (Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z)) =
      U.dualApply (Zᴴ * Z) - U.dualApply (Zᴴ) * Z - Zᴴ * U.dualApply Z + Zᴴ * Z := by
  have hterm : ∀ α : Fin U.r,
      (Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z) =
        (U.K α)ᴴ * (Zᴴ * Z) * (U.K α) - ((U.K α)ᴴ * Zᴴ * (U.K α)) * Z -
          Zᴴ * ((U.K α)ᴴ * Z * (U.K α)) + Zᴴ * ((U.K α)ᴴ * (U.K α)) * Z := by
    intro α
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ α : Fin U.r, ((U.K α)ᴴ * Zᴴ * U.K α) * Z) = U.dualApply (Zᴴ) * Z := by
    rw [← Matrix.sum_mul]; rfl
  have hs2 : (∑ α : Fin U.r, Zᴴ * ((U.K α)ᴴ * Z * U.K α)) = Zᴴ * U.dualApply Z := by
    rw [← Matrix.mul_sum]; rfl
  have hs3 : (∑ α : Fin U.r, Zᴴ * ((U.K α)ᴴ * U.K α) * Z) = Zᴴ * Z := by
    have h : (∑ α : Fin U.r, Zᴴ * ((U.K α)ᴴ * U.K α) * Z) =
        Zᴴ * (∑ α : Fin U.r, (U.K α)ᴴ * U.K α) * Z := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
    rw [h, U.trace_preserving, Matrix.mul_one]
  change U.dualApply (Zᴴ * Z) - (∑ α : Fin U.r, ((U.K α)ᴴ * Zᴴ * U.K α) * Z) -
      (∑ α : Fin U.r, Zᴴ * ((U.K α)ᴴ * Z * U.K α)) +
      (∑ α : Fin U.r, Zᴴ * ((U.K α)ᴴ * U.K α) * Z) = _
  rw [hs1, hs2, hs3]

/-- **Theorem B2 (Kadison–Schwarz Subharmonicity on Heisenberg Fixed Points)**:
    If `U.dualApply Z = Z`, then `U.dualApply (Zᴴ) = Zᴴ` and
    `U.dualApply (Zᴴ * Z) - Zᴴ * Z = ∑ α, (Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z)`,
    so `Zᴴ * Z ≼ₗ U.dualApply (Zᴴ * Z)`. -/
theorem dual_kadison_schwarz_of_fixed_point {d : ℕ} (U : CPTPMap d d)
    {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : U.dualApply Z = Z) :
    U.dualApply (Zᴴ) = Zᴴ ∧
    U.dualApply (Zᴴ * Z) - Zᴴ * Z =
      (∑ α : Fin U.r, (Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z)) ∧
    (Zᴴ * Z ≼ₗ U.dualApply (Zᴴ * Z)) := by
  have hZH : U.dualApply (Zᴴ) = Zᴴ := by
    rw [← U.dualApply_conjTranspose, hZ]
  have heq : U.dualApply (Zᴴ * Z) - Zᴴ * Z =
      ∑ α : Fin U.r, (Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z) := by
    rw [dual_multiplicative_defect_sum_sq, hZ, hZH]
    abel
  refine ⟨hZH, heq, ?_⟩
  rw [LoewnerLE, heq]
  exact isPSD_sum Finset.univ _ fun α _ => isPSD_conjTranspose_mul _

/-- **Theorem B3 (Frigerio–Verri / Lindblad–Kribs Fixed-Point Commutant Theorem)**:
    If `U : CPTPMap d d` admits a strictly positive definite fixed operator `ρ ≻ 0`
    (`U.apply ρ = ρ`), then for EVERY matrix `Z ∈ M_d(ℂ)`:
    `U.dualApply Z = Z ↔ ∀ α : Fin U.r, Z * U.K α = U.K α * Z`. -/
theorem heisenberg_fixed_iff_commutes_with_kraus {d : ℕ} (U : CPTPMap d d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsPD ρ) (hfix : U.apply ρ = ρ)
    (Z : Matrix (Fin d) (Fin d) ℂ) :
    U.dualApply Z = Z ↔ ∀ α : Fin U.r, Z * U.K α = U.K α * Z := by
  constructor
  · intro hZ α
    rcases dual_kadison_schwarz_of_fixed_point U hZ with ⟨_, heq, hle⟩
    have htr0 : Matrix.trace (ρ * (U.dualApply (Zᴴ * Z) - Zᴴ * Z)) = 0 := by
      rw [Matrix.mul_sub, trace_sub, ← U.trace_apply_mul ρ (Zᴴ * Z), hfix, sub_self]
    have hdiff0 : U.dualApply (Zᴴ * Z) - Zᴴ * Z = 0 :=
      eq_zero_of_isPD_isPSD_trace_mul_le_zero hρ hle (by rw [htr0, Complex.zero_re])
    rw [heq] at hdiff0
    have hsum_tr0 : (∑ β : Fin U.r,
        (Matrix.trace ((Z * U.K β - U.K β * Z)ᴴ * (Z * U.K β - U.K β * Z))).re) = 0 := by
      have h := congrArg (fun M => (Matrix.trace M).re) hdiff0
      rw [trace_sum, Complex.re_sum, trace_zero, Complex.zero_re] at h
      exact h
    have hα_tr0 : (Matrix.trace ((Z * U.K α - U.K α * Z)ᴴ * (Z * U.K α - U.K α * Z))).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun β _ =>
        (isPSD_conjTranspose_mul _).trace_re_nonneg)).mp hsum_tr0 α (Finset.mem_univ α)
    have hsub0 : Z * U.K α - U.K α * Z = 0 :=
      eq_zero_of_isPD_trace_conjTranspose_mul_le_zero (isPD_one d)
        (by rw [Matrix.one_mul, hα_tr0])
    exact sub_eq_zero.mp hsub0
  · intro hcomm
    unfold CPTPMap.dualApply
    have hterm : ∀ α : Fin U.r, (U.K α)ᴴ * Z * (U.K α) = ((U.K α)ᴴ * (U.K α)) * Z := by
      intro α
      rw [Matrix.mul_assoc, hcomm α, ← Matrix.mul_assoc]
    simp_rw [hterm, ← Matrix.sum_mul, U.trace_preserving, Matrix.one_mul]

/-- Multiplicative closure of Heisenberg fixed points under a faithful fixed state:
    if `U*(Z₁) = Z₁` and `U*(Z₂) = Z₂`, then `U*(Z₁ * Z₂) = Z₁ * Z₂` and `U*(Z₁ᴴ) = Z₁ᴴ`. -/
theorem heisenberg_fixed_mul_and_star {d : ℕ} (U : CPTPMap d d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsPD ρ) (hfix : U.apply ρ = ρ)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℂ}
    (h₁ : U.dualApply Z₁ = Z₁) (h₂ : U.dualApply Z₂ = Z₂) :
    U.dualApply (Z₁ * Z₂) = Z₁ * Z₂ ∧ U.dualApply (Z₁ᴴ) = Z₁ᴴ := by
  refine ⟨?_, (dual_kadison_schwarz_of_fixed_point U h₁).1⟩
  rw [heisenberg_fixed_iff_commutes_with_kraus U hρ hfix] at h₁ h₂ ⊢
  intro α
  calc
    (Z₁ * Z₂) * U.K α = Z₁ * (Z₂ * U.K α) := by simp [Matrix.mul_assoc]
    _ = Z₁ * (U.K α * Z₂) := by rw [h₂ α]
    _ = (Z₁ * U.K α) * Z₂ := by simp [Matrix.mul_assoc]
    _ = (U.K α) * (Z₁ * Z₂) := by rw [h₁ α]; simp [Matrix.mul_assoc]

/-! ## 5. Partial Traces and Induced Marginal Catalyst Channels -/

/-- Partial trace over the left tensor factor `ℂ^{d₁}` of `ℂ^{d₁} ⊗ ℂ^{d₂}`. -/
def partialTraceLeft (d₁ d₂ : ℕ)
    (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) : Matrix (Fin d₂) (Fin d₂) ℂ :=
  Matrix.of fun j₁ j₂ =>
    ∑ a : Fin d₁, M (finProdFinEquiv (a, j₁)) (finProdFinEquiv (a, j₂))

/-- Partial trace over the right tensor factor `ℂ^{d₂}` of `ℂ^{d₁} ⊗ ℂ^{d₂}`. -/
def partialTraceRight (d₁ d₂ : ℕ)
    (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  Matrix.of fun i₁ i₂ =>
    ∑ b : Fin d₂, M (finProdFinEquiv (i₁, b)) (finProdFinEquiv (i₂, b))

lemma partialTraceLeft_matTensor {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    partialTraceLeft d₁ d₂ (A ⊗ₘ B) = (Matrix.trace A) • B := by
  ext j₁ j₂
  simp only [partialTraceLeft, Matrix.of_apply, matTensor_apply, Equiv.symm_apply_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Finset.sum_mul]

lemma partialTraceRight_matTensor {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    partialTraceRight d₁ d₂ (A ⊗ₘ B) = (Matrix.trace B) • A := by
  ext i₁ i₂
  simp only [partialTraceRight, Matrix.of_apply, matTensor_apply, Equiv.symm_apply_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  rw [← Finset.mul_sum, mul_comm]

lemma trace_partialTraceRight {d₁ d₂ : ℕ}
    (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    Matrix.trace (partialTraceRight d₁ d₂ M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, partialTraceRight, Matrix.of_apply]
  have hprod : (∑ i : Fin d₁, ∑ b : Fin d₂, M (finProdFinEquiv (i, b)) (finProdFinEquiv (i, b))) =
      ∑ p : Fin d₁ × Fin d₂, M (finProdFinEquiv p) (finProdFinEquiv p) :=
    (Fintype.sum_prod_type (fun p : Fin d₁ × Fin d₂ => M (finProdFinEquiv p) (finProdFinEquiv p))).symm
  rw [hprod]
  exact finProdFinEquiv.sum_comp (fun q => M q q)

lemma trace_partialTraceLeft {d₁ d₂ : ℕ}
    (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    Matrix.trace (partialTraceLeft d₁ d₂ M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag, partialTraceLeft, Matrix.of_apply]
  rw [Finset.sum_comm]
  have hprod : (∑ a : Fin d₁, ∑ j : Fin d₂, M (finProdFinEquiv (a, j)) (finProdFinEquiv (a, j))) =
      ∑ p : Fin d₁ × Fin d₂, M (finProdFinEquiv p) (finProdFinEquiv p) :=
    (Fintype.sum_prod_type (fun p : Fin d₁ × Fin d₂ => M (finProdFinEquiv p) (finProdFinEquiv p))).symm
  rw [hprod]
  exact finProdFinEquiv.sum_comp (fun q => M q q)

/-- Kraus slice `<a| ⊗ I_{d₂}` for `partialTraceLeftCPTP`. -/
def partialTraceLeftKraus (d₁ d₂ : ℕ) (a : Fin d₁) :
    Matrix (Fin d₂) (Fin (d₁ * d₂)) ℂ :=
  Matrix.of fun j p => if p = finProdFinEquiv (a, j) then 1 else 0

/-- `partialTraceLeft` packaged as a finite-Kraus `CPTPMap (d₁ * d₂) d₂`. -/
abbrev partialTraceLeftCPTP (d₁ d₂ : ℕ) : CPTPMap (d₁ * d₂) d₂ where
  r := d₁
  K := partialTraceLeftKraus d₁ d₂
  trace_preserving := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      partialTraceLeftKraus, Matrix.of_apply]
    let pa := (finProdFinEquiv.symm p).1
    let pj := (finProdFinEquiv.symm p).2
    have hp_eq : p = finProdFinEquiv (pa, pj) := (finProdFinEquiv.apply_symm_apply p).symm
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.one_apply_eq, Finset.sum_eq_single pa]
      · rw [Finset.sum_eq_single pj]
        · simp [← hp_eq]
        · intro j _ hjp
          have hne : p ≠ finProdFinEquiv (pa, j) := by
            intro h
            have hinj := finProdFinEquiv.injective (hp_eq.symm.trans h)
            exact hjp (Prod.mk.inj hinj).2.symm
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro a _ hap
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : p ≠ finProdFinEquiv (a, j) := by
          intro h
          have hinj := finProdFinEquiv.injective (hp_eq.symm.trans h)
          exact hap (Prod.mk.inj hinj).1.symm
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [Matrix.one_apply_ne hpq]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hp : p = finProdFinEquiv (a, j)
      · have hq : q ≠ finProdFinEquiv (a, j) := fun h => hpq (hp.trans h.symm)
        simp [hp, hq]
      · simp [hp]

lemma partialTraceLeftCPTP_apply {d₁ d₂ : ℕ}
    (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    (partialTraceLeftCPTP d₁ d₂).apply M = partialTraceLeft d₁ d₂ M := by
  ext j₁ j₂
  simp only [CPTPMap.apply, partialTraceLeftCPTP, partialTraceLeftKraus, partialTraceLeft,
    Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (finProdFinEquiv (a, j₂))]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (finProdFinEquiv (a, j₁))]
    · simp
    · intro p _ hp; simp [hp]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro q _ hq; simp [hq]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Kraus slice `I_{d₁} ⊗ <b|` for `partialTraceRightCPTP`. -/
def partialTraceRightKraus (d₁ d₂ : ℕ) (b : Fin d₂) :
    Matrix (Fin d₁) (Fin (d₁ * d₂)) ℂ :=
  Matrix.of fun i p => if p = finProdFinEquiv (i, b) then 1 else 0

/-- `partialTraceRight` packaged as a finite-Kraus `CPTPMap (d₁ * d₂) d₁`. -/
abbrev partialTraceRightCPTP (d₁ d₂ : ℕ) : CPTPMap (d₁ * d₂) d₁ where
  r := d₂
  K := partialTraceRightKraus d₁ d₂
  trace_preserving := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      partialTraceRightKraus, Matrix.of_apply]
    let pi := (finProdFinEquiv.symm p).1
    let pb := (finProdFinEquiv.symm p).2
    have hp_eq : p = finProdFinEquiv (pi, pb) := (finProdFinEquiv.apply_symm_apply p).symm
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.one_apply_eq, Finset.sum_eq_single pb]
      · rw [Finset.sum_eq_single pi]
        · simp [← hp_eq]
        · intro i _ hip
          have hne : p ≠ finProdFinEquiv (i, pb) := by
            intro h
            have hinj := finProdFinEquiv.injective (hp_eq.symm.trans h)
            exact hip (Prod.mk.inj hinj).1.symm
          simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro b _ hbp
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : p ≠ finProdFinEquiv (i, b) := by
          intro h
          have hinj := finProdFinEquiv.injective (hp_eq.symm.trans h)
          exact hbp (Prod.mk.inj hinj).2.symm
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [Matrix.one_apply_ne hpq]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hp : p = finProdFinEquiv (i, b)
      · have hq : q ≠ finProdFinEquiv (i, b) := fun h => hpq (hp.trans h.symm)
        simp [hp, hq]
      · simp [hp]

lemma partialTraceRightCPTP_apply {d₁ d₂ : ℕ}
    (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    (partialTraceRightCPTP d₁ d₂).apply M = partialTraceRight d₁ d₂ M := by
  ext i₁ i₂
  simp only [CPTPMap.apply, partialTraceRightCPTP, partialTraceRightKraus, partialTraceRight,
    Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (finProdFinEquiv (i₂, b))]
  · simp only [↓reduceIte, star_one, mul_one]
    rw [Finset.sum_eq_single (finProdFinEquiv (i₁, b))]
    · simp
    · intro p _ hp; simp [hp]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro q _ hq; simp [hq]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Ket embedding `|x⟩ ⊗ I_{d₂}` mapping `ℂ^{d₂}` into `ℂ^{d₁} ⊗ ℂ^{d₂}`. -/
def ketEmbedLeft (d₁ d₂ : ℕ) (x : Fin d₁) : Matrix (Fin (d₁ * d₂)) (Fin d₂) ℂ :=
  (partialTraceLeftKraus d₁ d₂ x)ᴴ

/-- System matrix slices `M_{γ, b, x} = (<b| ⊗ I) * (Ψ.K γ) * (|x> ⊗ I) ∈ M_{d_c}(ℂ)`
    of a bipartite channel `Ψ : CPTPMap (d_in * d_c) (d_out * d_c)`. -/
def bipartiteKrausSlices {d_in d_out d_c : ℕ}
    (Ψ : CPTPMap (d_in * d_c) (d_out * d_c))
    (idx : Fin Ψ.r × Fin d_out × Fin d_in) : Matrix (Fin d_c) (Fin d_c) ℂ :=
  partialTraceLeftKraus d_out d_c idx.2.1 * Ψ.K idx.1 * ketEmbedLeft d_in d_c idx.2.2

/-- Kraus operators for `prependStateCPTP`. -/
def prependStateKraus {d_in : ℕ} (A : Matrix (Fin d_in) (Fin d_in) ℂ)
    (hA : IsDensityMatrix A) (d_c : ℕ) (a : Fin d_in) :
    Matrix (Fin (d_in * d_c)) (Fin d_c) ℂ :=
  let V : Matrix (Fin d_in) (Fin d_in) ℂ := hA.1.1.eigenvectorUnitary
  let ev := hA.1.1.eigenvalues
  ∑ x : Fin d_in, (((Real.sqrt (ev a) : ℝ) : ℂ) * V x a) • ketEmbedLeft d_in d_c x

/-- State-prepending CPTP channel `H ↦ A ⊗ₘ H` for any density matrix `A`. -/
abbrev prependStateCPTP {d_in : ℕ} (A : Matrix (Fin d_in) (Fin d_in) ℂ)
    (hA : IsDensityMatrix A) (d_c : ℕ) : CPTPMap d_c (d_in * d_c) where
  r := d_in
  K := prependStateKraus A hA d_c
  trace_preserving := by
    let V : Matrix (Fin d_in) (Fin d_in) ℂ := hA.1.1.eigenvectorUnitary
    let ev := hA.1.1.eigenvalues
    have hV : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.1.1.eigenvectorUnitary.2
    have hspec : A = V * Matrix.diagonal (fun a => (ev a : ℂ)) * Vᴴ := by
      have h := hA.1.1.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h; exact h
    have hev_nonneg : ∀ a : Fin d_in, 0 ≤ ev a := by
      intro a
      let v : Fin d_in → ℂ := V *ᵥ Pi.single a 1
      have hv := hA.1.2 v
      have hVv : Vᴴ *ᵥ v = Pi.single a 1 := by
        dsimp [v]; rw [mulVec_mulVec, hV, one_mulVec]
      have hqv : vecQuad A v = (ev a : ℂ) := by
        conv_lhs => rw [hspec]
        rw [vecQuad_conj, hVv, vecQuad_stdBasis, diagonal_apply_eq]
      rw [hqv, Complex.ofReal_re] at hv
      exact hv
    have hket_orth : ∀ x y : Fin d_in,
        (ketEmbedLeft d_in d_c x)ᴴ * ketEmbedLeft d_in d_c y =
          if x = y then (1 : Matrix (Fin d_c) (Fin d_c) ℂ) else 0 := by
      intro x y
      ext j₁ j₂
      simp only [ketEmbedLeft, conjTranspose_conjTranspose, Matrix.mul_apply,
        conjTranspose_apply, partialTraceLeftKraus, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        by_cases hj : j₁ = j₂
        · subst hj
          rw [Matrix.one_apply_eq, Finset.sum_eq_single (finProdFinEquiv (x, j₁))]
          · simp
          · intro p _ hp; simp [hp]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        · rw [Matrix.one_apply_ne hj]
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases hp : p = finProdFinEquiv (x, j₁)
          · subst hp
            simp [hj]
          · simp only [hp, ↓reduceIte, zero_mul]
      · simp only [hxy, ↓reduceIte, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p = finProdFinEquiv (x, j₁)
        · subst hp
          simp [hxy]
        · simp only [hp, ↓reduceIte, zero_mul]
    have hterm_a : ∀ a : Fin d_in,
        (prependStateKraus A hA d_c a)ᴴ * prependStateKraus A hA d_c a =
          ((ev a : ℂ)) • (1 : Matrix (Fin d_c) (Fin d_c) ℂ) := by
      intro a
      change (∑ x : Fin d_in, (((Real.sqrt (ev a) : ℝ) : ℂ) * V x a) • ketEmbedLeft d_in d_c x)ᴴ *
          (∑ y : Fin d_in, (((Real.sqrt (ev a) : ℝ) : ℂ) * V y a) • ketEmbedLeft d_in d_c y) = _
      rw [conjTranspose_sum, Matrix.sum_mul]
      have hinner : ∀ x : Fin d_in,
          ((((Real.sqrt (ev a) : ℝ) : ℂ) * V x a) • ketEmbedLeft d_in d_c x)ᴴ *
          (∑ y : Fin d_in, (((Real.sqrt (ev a) : ℝ) : ℂ) * V y a) • ketEmbedLeft d_in d_c y) =
            ((ev a : ℂ) * (star (V x a) * V x a)) • (1 : Matrix (Fin d_c) (Fin d_c) ℂ) := by
        intro x
        rw [conjTranspose_smul, Matrix.mul_sum, Finset.sum_eq_single x]
        · have h1 : (ketEmbedLeft d_in d_c x)ᴴ * ketEmbedLeft d_in d_c x = 1 := by
            rw [hket_orth x x]; simp
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1]
          congr 1
          change star (((Real.sqrt (ev a) : ℝ) : ℂ) * V x a) *
              (((Real.sqrt (ev a) : ℝ) : ℂ) * V x a) =
            (ev a : ℂ) * (star (V x a) * V x a)
          rw [star_mul', RCLike.star_def, Complex.conj_ofReal]
          have hsq : ((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ) = (ev a : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nonneg a)]
          calc
            (((Real.sqrt (ev a) : ℝ) : ℂ) * (starRingEnd ℂ) (V x a)) *
                (((Real.sqrt (ev a) : ℝ) : ℂ) * V x a)
                = (((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ)) *
                    ((starRingEnd ℂ) (V x a) * V x a) := by ring
            _ = (ev a : ℂ) * ((starRingEnd ℂ) (V x a) * V x a) := by rw [hsq]
        · intro y _ hyx
          have hne : x ≠ y := Ne.symm hyx
          have h0 : (ketEmbedLeft d_in d_c x)ᴴ * ketEmbedLeft d_in d_c y = 0 := by
            rw [hket_orth x y]; simp [hne]
          rw [Matrix.smul_mul, Matrix.mul_smul, h0, smul_zero, smul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      simp_rw [hinner, ← Finset.sum_smul, ← Finset.mul_sum]
      have hcol_norm : (∑ x : Fin d_in, star (V x a) * V x a) = 1 := by
        have haa := congrFun (congrFun hV a) a
        simpa [Matrix.mul_apply, conjTranspose_apply] using haa
      rw [hcol_norm, mul_one]
    simp_rw [hterm_a, ← Finset.sum_smul]
    have hsum_ev : (∑ a : Fin d_in, (ev a : ℂ)) = 1 := by
      have htrA : Matrix.trace A = 1 := hA.2
      conv_lhs at htrA => rw [hspec]
      rw [Matrix.trace_mul_cycle V _ Vᴴ, hV, Matrix.one_mul, Matrix.trace_diagonal] at htrA
      exact htrA
    rw [hsum_ev, one_smul]

lemma prependStateCPTP_apply {d_in : ℕ} (A : Matrix (Fin d_in) (Fin d_in) ℂ)
    (hA : IsDensityMatrix A) (d_c : ℕ) (H : Matrix (Fin d_c) (Fin d_c) ℂ) :
    (prependStateCPTP A hA d_c).apply H = A ⊗ₘ H := by
  let V : Matrix (Fin d_in) (Fin d_in) ℂ := hA.1.1.eigenvectorUnitary
  let ev := hA.1.1.eigenvalues
  have hV : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.1.1.eigenvectorUnitary.2
  have hspec : A = V * Matrix.diagonal (fun a => (ev a : ℂ)) * Vᴴ := by
    have h := hA.1.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h; exact h
  have hev_nonneg : ∀ a : Fin d_in, 0 ≤ ev a := by
    intro a
    let v : Fin d_in → ℂ := V *ᵥ Pi.single a 1
    have hv := hA.1.2 v
    have hVv : Vᴴ *ᵥ v = Pi.single a 1 := by
      dsimp [v]; rw [mulVec_mulVec, hV, one_mulVec]
    have hqv : vecQuad A v = (ev a : ℂ) := by
      conv_lhs => rw [hspec]
      rw [vecQuad_conj, hVv, vecQuad_stdBasis, diagonal_apply_eq]
    rw [hqv, Complex.ofReal_re] at hv
    exact hv
  ext p q
  let xp := (finProdFinEquiv.symm p).1
  let jp := (finProdFinEquiv.symm p).2
  let xq := (finProdFinEquiv.symm q).1
  let jq := (finProdFinEquiv.symm q).2
  have hket_apply : ∀ (x : Fin d_in) (r : Fin (d_in * d_c)) (j : Fin d_c),
      ketEmbedLeft d_in d_c x r j = if r = finProdFinEquiv (x, j) then 1 else 0 := by
    intro x r j
    simp [ketEmbedLeft, conjTranspose_apply, partialTraceLeftKraus]
  have hK_entry : ∀ (a : Fin d_in) (r : Fin (d_in * d_c)) (j : Fin d_c),
      prependStateKraus A hA d_c a r j =
        if j = (finProdFinEquiv.symm r).2 then
          ((Real.sqrt (ev a) : ℝ) : ℂ) * V (finProdFinEquiv.symm r).1 a
        else 0 := by
    intro a r j
    unfold prependStateKraus
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hket_apply]
    have hr_eq : r = finProdFinEquiv ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2) :=
      (finProdFinEquiv.apply_symm_apply r).symm
    rw [Finset.sum_eq_single (finProdFinEquiv.symm r).1]
    · by_cases hj : j = (finProdFinEquiv.symm r).2
      · rw [hj]
        simp only [← hr_eq, ↓reduceIte, mul_one]
        rfl
      · have hne : r ≠ finProdFinEquiv ((finProdFinEquiv.symm r).1, j) := by
          intro h
          have hinj := finProdFinEquiv.injective (hr_eq.symm.trans h)
          exact hj (Prod.mk.inj hinj).2.symm
        simp only [hne, hj, ↓reduceIte, mul_zero]
    · intro x _ hx
      have hne : r ≠ finProdFinEquiv (x, j) := by
        intro h
        have hinj := finProdFinEquiv.injective (hr_eq.symm.trans h)
        exact hx (Prod.mk.inj hinj).1.symm
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  unfold CPTPMap.apply prependStateCPTP
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, matTensor_apply]
  have hterm : ∀ a : Fin d_in,
      (∑ k : Fin d_c, (∑ l : Fin d_c, prependStateKraus A hA d_c a p l * H l k) *
        star (prependStateKraus A hA d_c a q k)) =
      ((ev a : ℂ) * V xp a * star (V xq a)) * H jp jq := by
    intro a
    rw [Finset.sum_eq_single jq]
    · rw [Finset.sum_eq_single jp]
      · rw [hK_entry a p jp, hK_entry a q jq]
        have hjp_eq : jp = (finProdFinEquiv.symm p).2 := rfl
        have hjq_eq : jq = (finProdFinEquiv.symm q).2 := rfl
        simp only [← hjp_eq, ← hjq_eq, ↓reduceIte]
        change (((Real.sqrt (ev a) : ℝ) : ℂ) * V xp a * H jp jq) *
            star (((Real.sqrt (ev a) : ℝ) : ℂ) * V xq a) = _
        simp only [star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ) = (ev a : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nonneg a)]
        calc
          (((Real.sqrt (ev a) : ℝ) : ℂ) * V xp a * H jp jq) *
              (((Real.sqrt (ev a) : ℝ) : ℂ) * (starRingEnd ℂ) (V xq a))
              = ((((Real.sqrt (ev a) : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ)) *
                  V xp a * (starRingEnd ℂ) (V xq a)) * H jp jq := by ring
          _ = ((ev a : ℂ) * V xp a * (starRingEnd ℂ) (V xq a)) * H jp jq := by rw [hsq]
      · intro l _ hlj
        have hlp : l ≠ (finProdFinEquiv.symm p).2 := hlj
        rw [hK_entry a p l]
        simp only [hlp, ↓reduceIte, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro k _ hkj
      have hkq : k ≠ (finProdFinEquiv.symm q).2 := hkj
      rw [hK_entry a q k]
      simp only [hkq, ↓reduceIte, star_zero, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  conv_rhs => rw [hspec]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [conjTranspose_apply, RCLike.star_def]
  ring

/-- Marginal CPTP channel `U_A(H) = Tr_{d_out} Ψ(A ⊗ₘ H)` induced on the catalyst register. -/
abbrev inducedCatalystChannel {d_in d_out d_c : ℕ}
    (Ψ : CPTPMap (d_in * d_c) (d_out * d_c))
    (A : Matrix (Fin d_in) (Fin d_in) ℂ) (hA : IsDensityMatrix A) :
    CPTPMap d_c d_c :=
  (partialTraceLeftCPTP d_out d_c).comp (Ψ.comp (prependStateCPTP A hA d_c))

lemma inducedCatalystChannel_apply {d_in d_out d_c : ℕ}
    (Ψ : CPTPMap (d_in * d_c) (d_out * d_c))
    (A : Matrix (Fin d_in) (Fin d_in) ℂ) (hA : IsDensityMatrix A)
    (H : Matrix (Fin d_c) (Fin d_c) ℂ) :
    (inducedCatalystChannel Ψ A hA).apply H =
      partialTraceLeft d_out d_c (Ψ.apply (A ⊗ₘ H)) := by
  unfold inducedCatalystChannel
  rw [CPTPMap.comp_apply, CPTPMap.comp_apply, prependStateCPTP_apply, partialTraceLeftCPTP_apply]

lemma inducedCatalystChannel_fixes_catalyst {d_in d_out d_c : ℕ}
    (Ψ : CPTPMap (d_in * d_c) (d_out * d_c))
    (A : Matrix (Fin d_in) (Fin d_in) ℂ) (hA : IsDensityMatrix A)
    (D : Matrix (Fin d_out) (Fin d_out) ℂ) (hD_tr : Matrix.trace D = 1)
    (K_c : Matrix (Fin d_c) (Fin d_c) ℂ)
    (hconv : Ψ.apply (A ⊗ₘ K_c) = D ⊗ₘ K_c) :
    (inducedCatalystChannel Ψ A hA).apply K_c = K_c := by
  rw [inducedCatalystChannel_apply, hconv, partialTraceLeft_matTensor, hD_tr, one_smul]

/-- Crucial common-span theorem: for ANY faithful (full-rank) input state `A ≻ 0`, the Kraus
    operators of `inducedCatalystChannel Ψ A _ ` span the exact same `ℂ`-linear subspace
    `Submodule.span ℂ (Set.range (bipartiteKrausSlices Ψ))`, completely independent of `A`! -/
theorem inducedCatalystChannel_kraus_span_eq_slices {d_in d_out d_c : ℕ}
    (Ψ : CPTPMap (d_in * d_c) (d_out * d_c))
    (A : Matrix (Fin d_in) (Fin d_in) ℂ) (hA : IsFaithfulState A) :
    Submodule.span ℂ (Set.range (inducedCatalystChannel Ψ A hA.isDensityMatrix).K) =
      Submodule.span ℂ (Set.range (bipartiteKrausSlices Ψ)) := by
  let V : Matrix (Fin d_in) (Fin d_in) ℂ := hA.1.isPSD.1.eigenvectorUnitary
  let ev := hA.1.isPSD.1.eigenvalues
  have hV : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.1.isPSD.1.eigenvectorUnitary.2
  have hVV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hA.1.isPSD.1.eigenvectorUnitary.2
  have hspec : A = V * Matrix.diagonal (fun a => (ev a : ℂ)) * Vᴴ := by
    have h := hA.1.isPSD.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h; exact h
  have hev_pos : ∀ a : Fin d_in, 0 < ev a := by
    intro a
    let v : Fin d_in → ℂ := V *ᵥ Pi.single a 1
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : Vᴴ *ᵥ v = Pi.single a 1 := by dsimp [v]; rw [mulVec_mulVec, hV, one_mulVec]
      rw [h0, mulVec_zero] at h1
      have ha := congrFun h1 a
      simp at ha
    have hv := hA.1.2 v hv_ne
    have hVv : Vᴴ *ᵥ v = Pi.single a 1 := by dsimp [v]; rw [mulVec_mulVec, hV, one_mulVec]
    have hqv : vecQuad A v = (ev a : ℂ) := by
      conv_lhs => rw [hspec]
      rw [vecQuad_conj, hVv, vecQuad_stdBasis, diagonal_apply_eq]
    rw [hqv, Complex.ofReal_re] at hv
    exact hv
  let K_ind : Fin (d_out * (Ψ.r * d_in)) → Matrix (Fin d_c) (Fin d_c) ℂ :=
    ((partialTraceLeftCPTP d_out d_c).comp (Ψ.comp (prependStateCPTP A hA.isDensityMatrix d_c))).K
  change Submodule.span ℂ (Set.range K_ind) =
    Submodule.span ℂ (Set.range (bipartiteKrausSlices Ψ))
  have hK_formula : ∀ (b : Fin d_out) (γ : Fin Ψ.r) (a : Fin d_in),
      K_ind (finProdFinEquiv (b, finProdFinEquiv (γ, a))) =
      ∑ x : Fin d_in, (((Real.sqrt (ev a) : ℝ) : ℂ) * V x a) •
        bipartiteKrausSlices Ψ (γ, b, x) := by
    intro b γ a
    change partialTraceLeftKraus d_out d_c
        (finProdFinEquiv.symm (finProdFinEquiv (b, finProdFinEquiv (γ, a)))).1 *
      (Ψ.K (finProdFinEquiv.symm
          (finProdFinEquiv.symm (finProdFinEquiv (b, finProdFinEquiv (γ, a)))).2).1 *
        prependStateKraus A hA.isDensityMatrix d_c
          (finProdFinEquiv.symm
            (finProdFinEquiv.symm (finProdFinEquiv (b, finProdFinEquiv (γ, a)))).2).2) = _
    simp only [Equiv.symm_apply_apply]
    unfold prependStateKraus
    rw [Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.mul_smul]
    simp only [bipartiteKrausSlices, Matrix.mul_assoc]
    rfl
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    let b : Fin d_out := (finProdFinEquiv.symm p).1
    let q : Fin (Ψ.r * d_in) := (finProdFinEquiv.symm p).2
    let γ : Fin Ψ.r := (finProdFinEquiv.symm q).1
    let a : Fin d_in := (finProdFinEquiv.symm q).2
    have hq_eq : finProdFinEquiv (γ, a) = q := finProdFinEquiv.apply_symm_apply q
    have hp : p = finProdFinEquiv (b, finProdFinEquiv (γ, a)) := by
      rw [hq_eq]; exact (finProdFinEquiv.apply_symm_apply p).symm
    rw [hp, hK_formula b γ a]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(γ, b, x), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨γ, b, x₀⟩, rfl⟩
    have hinv_sum : ∑ a : Fin d_in,
        (star (V x₀ a) * (((Real.sqrt (ev a))⁻¹ : ℝ) : ℂ)) •
          K_ind (finProdFinEquiv (b, finProdFinEquiv (γ, a))) =
        bipartiteKrausSlices Ψ (γ, b, x₀) := by
      simp_rw [hK_formula b γ]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      have hterm_x : ∀ x : Fin d_in,
          (∑ a : Fin d_in,
            (star (V x₀ a) * (((Real.sqrt (ev a))⁻¹ : ℝ) : ℂ)) •
              ((((Real.sqrt (ev a) : ℝ) : ℂ) * V x a) • bipartiteKrausSlices Ψ (γ, b, x))) =
          (if x = x₀ then (1 : ℂ) else 0) • bipartiteKrausSlices Ψ (γ, b, x) := by
        intro x
        simp_rw [smul_smul]
        rw [← Finset.sum_smul]
        congr 1
        have hcoef : ∀ a : Fin d_in,
            (star (V x₀ a) * (((Real.sqrt (ev a))⁻¹ : ℝ) : ℂ)) *
              (((Real.sqrt (ev a) : ℝ) : ℂ) * V x a) =
            V x a * star (V x₀ a) := by
          intro a
          calc
            (star (V x₀ a) * (((Real.sqrt (ev a))⁻¹ : ℝ) : ℂ)) *
                (((Real.sqrt (ev a) : ℝ) : ℂ) * V x a)
                = ((((Real.sqrt (ev a))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (ev a) : ℝ) : ℂ)) *
                    (V x a * star (V x₀ a)) := by ring
            _ = V x a * star (V x₀ a) := by
                rw [← Complex.ofReal_mul,
                  inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hev_pos a))),
                  Complex.ofReal_one, one_mul]
        simp_rw [hcoef]
        have hxx₀ := congrFun (congrFun hVV x) x₀
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hxx₀
        exact hxx₀
      simp_rw [hterm_x]
      rw [Finset.sum_eq_single x₀]
      · simp
      · intro x _ hxx₀; simp [hxx₀]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [← hinv_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end CatalystCenterPetz
