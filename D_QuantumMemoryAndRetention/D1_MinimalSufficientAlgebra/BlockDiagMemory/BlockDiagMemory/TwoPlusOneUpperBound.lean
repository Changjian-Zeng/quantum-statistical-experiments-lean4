import BlockDiagMemory.BlockDiagCoveringRate

/-!
# Single-Affine-Line Three-Point Upper Bound for `M_2(ℂ) ⊕ M_1(ℂ)` Memory

This module establishes the operator-monotone / Petz-moment machinery and the three-point
single-affine-line converse bound showing that for the explicit faithful three-dimensional
experiments `sepSourceX` and `sepTargetY` (`R = 2^100`), every exact conversion mediated by the
direct-sum block-diagonal memory `M_2(ℂ) ⊕ M_1(ℂ)` has rate strictly bounded by
`(1.27 + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50 = 0.82`:

1. **Loewner-Heinz Square-Root Monotonicity, Kubo-Ando Dyadic Geometric Mean, and Petz DPI**:
   * Elementary proof of `A ≥ 0, B > 0, A^2 ≤ B^2 ⟹ A ≤ B` (`operator_sqrt_monotone`);
   * `2 × 2` block-PSD characterization and superadditivity of the Kubo-Ando geometric mean,
     iterated along dyadic rationals `k / 2^m ∈ [0, 1]`;
   * Operator monotonicity of `u ↦ u^t` for all `t ∈ (0, 1)` (`psdRpow_mono_of_loewnerLE`) and
     Ando-Lieb joint concavity of `petzMoment A B t = Re Tr(A^t B^{1-t})`;
   * Discrete Weyl unitary twirling of partial trace and the Petz data processing inequality
     `petzMoment A B t ≤ petzMoment (Φ(A)) (Φ(B)) t` under arbitrary `CPTPMap` channels.
2. **Simultaneous Two-Dimensional Rank-One Decomposition and `W_n(t)` Sandwich**:
   * Every dominated `2 × 2` state pair `(ρ₂, σ₂)` (`c₁ σ₂ ≤ ρ₂ ≤ c₂ σ₂`, `0 < c₁ ≤ c₂`) admits
     `ρ₂ = p₁ U + p₂ V`, `σ₂ = q₁ U + q₂ V` (`U = |u⟩⟨u|`, `V = |v⟩⟨v|`, `‖u‖ = ‖v‖ = 1`,
     `p₁ q₂ ≥ p₂ q₁`), yielding on `M_2(ℂ) ⊕ M_1(ℂ)` the universal constant-free sandwich
     `W_n(t) ≤ P_{Z_n}(t) ≤ 8 G_{Z_n}(t) + 4 W_n(t)` with `W_n(t) = |⟨u, v⟩|^2 p₁^t q₂^{1-t}`,
     together with a `2 × 2` block-PSD witness `E_{Z_n}` of trace `∑_{i=0}^2 √(p_i q_i)`.
3. **Explicit `R = 2^100` Faithful 3D Pair `(sepSourceX, sepTargetY)` and Rate Bound `< 0.82`**:
   * Proofs of `IsFaithfulState` for all four states of `sepSourceX` `(50, 3, 1, 10^6)` and
     `sepTargetY` `(4, 5/2, 4/5, 1000)`;
   * Oblique idempotent `2 × 2` block-PSD upper bound `∑_{i=0}^2 √(p_i q_i) ≤ (6 R^{-500})^m`
     and evaluation at `t₀ = 1/200`, `t₁ = 199/200`, `t_* = 21/50`, proving
     `(m : ℝ) / (n : ℝ) ≤ (1.27 + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50` for all `n ≥ 3`.
-/

noncomputable section

namespace BlockDiagMemory

open Matrix BigOperators ComplexConjugate Classical
open scoped MatrixOrder ComplexOrder Kronecker

/-! ## 1. Strictly Positive Definite Powers and Loewner-Heinz Square-Root Monotonicity -/

/-- Every eigenvalue of a strictly positive definite matrix `M.PosDef` is strictly positive. -/
lemma posDef_eigenvalues_pos {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosDef) (i : idx) :
    0 < hM.posSemidef.isHermitian.eigenvalues i := by
  let hH := hM.posSemidef.isHermitian
  let b := (hH.eigenvectorBasis i).ofLp
  have hb_norm : star b ⬝ᵥ b = 1 := by
    have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa using h
  have hb_ne : b ≠ 0 := by
    intro h0; simp [h0] at hb_norm
  have hpos : 0 < (star b ⬝ᵥ (M *ᵥ b)).re := by
    have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hb_ne
    exact (Complex.lt_def.mp h).1
  have heig : M *ᵥ b = ((hH.eigenvalues i : ℝ) : ℂ) • b := hH.mulVec_eigenvectorBasis i
  rw [heig, dotProduct_smul, hb_norm, smul_eq_mul, mul_one, Complex.ofReal_re] at hpos
  exact hpos

/-- Spectral formula for `psdRpow` of a positive semidefinite matrix `M` in terms of any unitary
diagonalization `M = U * diagonal (Complex.ofReal ∘ d) * Uᴴ` with `d ≥ 0`. -/
lemma psdRpow_eq_of_unitary_diag {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M U : Matrix idx idx ℂ} (hM : M.PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup idx ℂ) (d : idx → ℝ)
    (hspec : M = U * diagonal (fun i => (d i : ℂ)) * Uᴴ) (s : ℝ) :
    psdRpow M hM s =
      U * diagonal (fun i => ((if 0 < d i then (d i) ^ s else 0 : ℝ) : ℂ)) * Uᴴ := by
  unfold psdRpow
  rw [hermitian_cfc_eq_of_unitary_diag hM.isHermitian hU d hspec]

/-- For `M.PosDef`, `psdRpow M hM.posSemidef s` is strictly positive definite for every `s : ℝ`,
and `psdRpow M _ s * psdRpow M _ t = psdRpow M _ (s + t)`, `psdRpow M _ 0 = 1`. -/
lemma posDef_psdRpow_props {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosDef) :
    (∀ s : ℝ, (psdRpow M hM.posSemidef s).PosDef) ∧
    (∀ s t : ℝ, psdRpow M hM.posSemidef s * psdRpow M hM.posSemidef t =
      psdRpow M hM.posSemidef (s + t)) ∧
    psdRpow M hM.posSemidef 0 = 1 := by
  let hH := hM.posSemidef.isHermitian
  have hU_mem : (hH.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
    hH.eigenvectorUnitary.2
  have hUU : (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hU_mem
  have hUU' : (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hU_mem
  have hspec : M = (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
  have hev_pos : ∀ i : idx, 0 < ev i := by
    intro i; rw [hev]; exact posDef_eigenvalues_pos hM i
  rw [← hev] at hspec
  obtain ⟨U, hU_eq⟩ : ∃ U : Matrix idx idx ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
  rw [← hU_eq] at hU_mem hUU hUU' hspec
  have hrpow : ∀ s : ℝ, psdRpow M hM.posSemidef s =
      U * diagonal (fun i => (((ev i) ^ s : ℝ) : ℂ)) * Uᴴ := by
    intro s
    rw [psdRpow_eq_of_unitary_diag hM.posSemidef hU_mem ev hspec s]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [hev_pos i]
    · simp [hij]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hpsd : (psdRpow M hM.posSemidef s).PosSemidef := psdRpow_posSemidef M hM.posSemidef s
    rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hpsd]
    have hinv : (U * diagonal (fun i => (((ev i) ^ (-s) : ℝ) : ℂ)) * Uᴴ) *
        psdRpow M hM.posSemidef s = 1 := by
      rw [hrpow s]
      have hassoc : (U * diagonal (fun i => (((ev i) ^ (-s) : ℝ) : ℂ)) * Uᴴ) *
          (U * diagonal (fun i => (((ev i) ^ s : ℝ) : ℂ)) * Uᴴ) =
          U * (diagonal (fun i => (((ev i) ^ (-s) : ℝ) : ℂ)) *
            diagonal (fun i => (((ev i) ^ s : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
      rw [hassoc, Matrix.diagonal_mul_diagonal]
      have hdiag1 : diagonal (fun i => (((ev i) ^ (-s) : ℝ) : ℂ) * (((ev i) ^ s : ℝ) : ℂ)) = 1 := by
        rw [← Matrix.diagonal_one]
        refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
        norm_cast
        rw [← Real.rpow_add (hev_pos i), neg_add_cancel, Real.rpow_zero]
      rw [hdiag1, Matrix.mul_one, hUU']
    intro u v huv
    have h := congr_arg (U * diagonal (fun i => (((ev i) ^ (-s) : ℝ) : ℂ)) * Uᴴ).mulVec huv
    simpa [Matrix.mulVec_mulVec, hinv] using h
  · intro s t
    rw [hrpow s, hrpow t, hrpow (s + t)]
    have hassoc : (U * diagonal (fun i => (((ev i) ^ s : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => (((ev i) ^ t : ℝ) : ℂ)) * Uᴴ) =
        U * (diagonal (fun i => (((ev i) ^ s : ℝ) : ℂ)) *
          diagonal (fun i => (((ev i) ^ t : ℝ) : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [hassoc, Matrix.diagonal_mul_diagonal]
    congr 2
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
    norm_cast
    exact (Real.rpow_add (hev_pos i) s t).symm
  · rw [hrpow 0]
    simp [Real.rpow_zero, Matrix.diagonal_one, hUU']

/-- Proof-argument-free real matrix power `M^p` for positive semidefinite matrices (`0` outside
`PosSemidef`), coinciding with `psdRpow M hM p` whenever `hM : M.PosSemidef`. -/
def matRpow {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (p : ℝ) : Matrix idx idx ℂ :=
  if h : M.PosSemidef then psdRpow M h p else 0

lemma matRpow_eq_psdRpow {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) (p : ℝ) :
    matRpow M p = psdRpow M hM p := by
  unfold matRpow
  split_ifs
  rfl

lemma matRpow_posSemidef {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (p : ℝ) :
    (matRpow M p).PosSemidef := by
  unfold matRpow
  split_ifs with h
  · exact psdRpow_posSemidef M h p
  · exact Matrix.PosSemidef.zero

lemma matRpow_isHermitian {idx : Type*} [Fintype idx] [DecidableEq idx]
    (M : Matrix idx idx ℂ) (p : ℝ) :
    (matRpow M p).IsHermitian :=
  (matRpow_posSemidef M p).isHermitian

/-- **Loewner-Heinz Square-Root Monotonicity Lemma**:
If `A ≥ 0`, `B > 0`, and `A^2 ≤ B^2`, then `A ≤ B`. -/
theorem operator_sqrt_monotone {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.PosSemidef) (hB : B.PosDef)
    (hsq : LoewnerLE (A * A) (B * B)) :
    LoewnerLE A B := by
  obtain ⟨_, hB_mul, hB_zero⟩ := posDef_psdRpow_props hB
  let S := psdRpow B hB.posSemidef (1 / 2)
  let S_inv := psdRpow B hB.posSemidef (-1 / 2)
  have hS_herm : S.IsHermitian := (psdRpow_posSemidef B hB.posSemidef (1 / 2)).isHermitian
  have hSinv_herm : S_inv.IsHermitian := (psdRpow_posSemidef B hB.posSemidef (-1 / 2)).isHermitian
  have hSSinv : S * S_inv = 1 := by
    dsimp only [S, S_inv]; rw [hB_mul]; norm_num [hB_zero]
  have hSinvS : S_inv * S = 1 := by
    dsimp only [S, S_inv]; rw [hB_mul]; norm_num [hB_zero]
  have hSS : S * S = B := by
    dsimp only [S]
    rw [psdRpow_half_eq_sqrt B hB.posSemidef]
    exact CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  let C := S_inv * A * S_inv
  have hC_psd : C.PosSemidef := by
    have hEq : C = S_inv * A * S_invᴴ := by dsimp only [C]; rw [hSinv_herm.eq]
    rw [hEq]; exact hA.mul_mul_conjTranspose_same S_inv
  -- Show every eigenvalue `μ_i` of `C` is `≤ 1`:
  have heig_le1 : ∀ i : idx, hC_psd.isHermitian.eigenvalues i ≤ 1 := by
    intro i
    let μ := hC_psd.isHermitian.eigenvalues i
    have hμ_nn : 0 ≤ μ := hC_psd.eigenvalues_nonneg i
    let v := (hC_psd.isHermitian.eigenvectorBasis i).ofLp
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h := orthonormal_iff_ite.mp hC_psd.isHermitian.eigenvectorBasis.orthonormal i i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa using h
    have hCv : C *ᵥ v = (μ : ℂ) • v := hC_psd.isHermitian.mulVec_eigenvectorBasis i
    let u := S_inv *ᵥ v
    have hBu : B *ᵥ u = S *ᵥ v := by
      dsimp only [u]
      rw [← hSS, Matrix.mulVec_mulVec, Matrix.mul_assoc, hSSinv, Matrix.mul_one]
    have hAu : A *ᵥ u = (μ : ℂ) • (B *ᵥ u) := by
      calc A *ᵥ u = (1 * A) *ᵥ u := by rw [Matrix.one_mul]
        _ = (S * S_inv * A) *ᵥ (S_inv *ᵥ v) := by rw [hSSinv]
        _ = S *ᵥ (C *ᵥ v) := by dsimp only [C]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (μ : ℂ) • (S *ᵥ v) := by rw [hCv, Matrix.mulVec_smul]
        _ = (μ : ℂ) • (B *ᵥ u) := by rw [hBu]
    have hBu_ne : B *ᵥ u ≠ 0 := by
      intro h0
      have hv0 : v = 0 := by
        calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
          _ = S_inv *ᵥ (S *ᵥ v) := by rw [← hSinvS, Matrix.mulVec_mulVec]
          _ = 0 := by rw [← hBu, h0, Matrix.mulVec_zero]
      simp [hv0] at hv_norm
    have hBu_pos : 0 < (star (B *ᵥ u) ⬝ᵥ (B *ᵥ u)).re := by
      rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_re]
      by_contra hle
      have h0 : ∑ k : idx, ‖(B *ᵥ u) k‖ ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun k _ => sq_nonneg _)
      have : star (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = 0 := by
        rw [star_dotProduct_self_eq_sum_norm_sq, h0, Complex.ofReal_zero]
      exact hBu_ne ((star_dotProduct_self_eq_zero_iff _).mp this)
    have hquad := hsq.re_dotProduct_nonneg u
    change 0 ≤ (star u ⬝ᵥ ((B * B - A * A) *ᵥ u)).re at hquad
    have hBBu : star u ⬝ᵥ ((B * B) *ᵥ u) = star (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
      symm
      rw [Matrix.star_mulVec B u, hB.posSemidef.isHermitian.eq, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    have hAAu : star u ⬝ᵥ ((A * A) *ᵥ u) = ((μ ^ 2 : ℝ) : ℂ) * (star (B *ᵥ u) ⬝ᵥ (B *ᵥ u)) := by
      calc star u ⬝ᵥ ((A * A) *ᵥ u) = star (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
            symm
            rw [Matrix.star_mulVec A u, hA.isHermitian.eq, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec]
        _ = star ((μ : ℂ) • (B *ᵥ u)) ⬝ᵥ ((μ : ℂ) • (B *ᵥ u)) := by rw [hAu]
        _ = ((μ ^ 2 : ℝ) : ℂ) * (star (B *ᵥ u) ⬝ᵥ (B *ᵥ u)) := by
            simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
              RCLike.star_def, Complex.conj_ofReal]
            push_cast; ring
    have him0 : (star (B *ᵥ u) ⬝ᵥ (B *ᵥ u)).im = 0 := by
      rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_im]
    rw [Matrix.sub_mulVec, dotProduct_sub, hBBu, hAAu, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, him0, mul_zero, sub_zero] at hquad
    have hμ_sq : μ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hC_le1 : LoewnerLE C 1 := by
    let hCH := hC_psd.isHermitian
    let U_C : Matrix idx idx ℂ := hCH.eigenvectorUnitary
    have hUC_mem : U_C ∈ Matrix.unitaryGroup idx ℂ := hCH.eigenvectorUnitary.2
    have hUC_mul : U_C * U_Cᴴ = 1 := Unitary.mul_star_self_of_mem hUC_mem
    have hC_spec : C = U_C * diagonal (Complex.ofReal ∘ hCH.eigenvalues) * U_Cᴴ := by
      have h := hCH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
    have hone : (1 : Matrix idx idx ℂ) = U_C * diagonal (fun _ => (1 : ℂ)) * U_Cᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUC_mul]
    obtain ⟨evC, hevC⟩ : ∃ evC : idx → ℝ, evC = hCH.eigenvalues := ⟨_, rfl⟩
    have hevC_le : ∀ i, evC i ≤ 1 := by rw [hevC]; exact heig_le1
    rw [← hevC] at hC_spec
    rw [LoewnerLE]
    have hdiff : (1 : Matrix idx idx ℂ) - C =
        U_C * diagonal (fun i => ((1 - evC i : ℝ) : ℂ)) * U_Cᴴ := by
      rw [hone, hC_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U_C
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (hevC_le i)
  have hconj := loewnerLE_conjTranspose_mul_mul hC_le1 S
  rw [hS_herm.eq, Matrix.mul_one, hSS] at hconj
  have hSCS : S * C * S = A := by
    dsimp only [C]
    calc S * (S_inv * A * S_inv) * S = (S * S_inv) * A * (S_inv * S) := by
          simp [Matrix.mul_assoc]
      _ = A := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
  rwa [hSCS] at hconj

/-! ## 2. Proof-Argument-Free Kubo-Ando Geometric Mean and Dyadic Power Recursion -/

/-- Proof-argument-free Kubo-Ando geometric mean `Y^{1/2} (Y^{-1/2} X Y^{-1/2})^{1/2} Y^{1/2}`,
well-defined on all square matrices via `matRpow`. -/
def rawGeomMean {idx : Type*} [Fintype idx] [DecidableEq idx]
    (X Y : Matrix idx idx ℂ) : Matrix idx idx ℂ :=
  matRpow Y (1 / 2) *
    matRpow (matRpow Y (-1 / 2) * X * matRpow Y (-1 / 2)) (1 / 2) *
    matRpow Y (1 / 2)

lemma rawGeomMean_eq_posDef {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X Y : Matrix idx idx ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    rawGeomMean X Y =
      psdRpow Y hY.posSemidef (1 / 2) *
        CFC.sqrt (psdRpow Y hY.posSemidef (-1 / 2) * X * psdRpow Y hY.posSemidef (-1 / 2)) *
        psdRpow Y hY.posSemidef (1 / 2) := by
  unfold rawGeomMean
  rw [matRpow_eq_psdRpow hY.posSemidef (1 / 2), matRpow_eq_psdRpow hY.posSemidef (-1 / 2)]
  have hSinv_herm : (psdRpow Y hY.posSemidef (-1 / 2)).IsHermitian :=
    (psdRpow_posSemidef Y hY.posSemidef (-1 / 2)).isHermitian
  have hinner_psd :
      (psdRpow Y hY.posSemidef (-1 / 2) * X * psdRpow Y hY.posSemidef (-1 / 2)).PosSemidef := by
    have hEq : psdRpow Y hY.posSemidef (-1 / 2) * X * psdRpow Y hY.posSemidef (-1 / 2) =
        psdRpow Y hY.posSemidef (-1 / 2) * X * (psdRpow Y hY.posSemidef (-1 / 2))ᴴ := by
      rw [hSinv_herm.eq]
    rw [hEq]
    exact hX.posSemidef.mul_mul_conjTranspose_same _
  rw [matRpow_eq_psdRpow hinner_psd (1 / 2), psdRpow_half_eq_sqrt _ hinner_psd]

/-- `2 × 2` block characterization and positivity of `rawGeomMean X Y` for `X, Y > 0`. -/
lemma rawGeomMean_posDef_and_block {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X Y : Matrix idx idx ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    (rawGeomMean X Y).PosDef ∧
    (Matrix.fromBlocks X (rawGeomMean X Y) (rawGeomMean X Y) Y).PosSemidef ∧
    (∀ {F : Matrix idx idx ℂ}, F.PosSemidef →
      (Matrix.fromBlocks X F F Y).PosSemidef → LoewnerLE F (rawGeomMean X Y)) := by
  rw [rawGeomMean_eq_posDef hX hY]
  obtain ⟨hY_pd, hY_mul, hY_zero⟩ := posDef_psdRpow_props hY
  let S := psdRpow Y hY.posSemidef (1 / 2)
  let S_inv := psdRpow Y hY.posSemidef (-1 / 2)
  have hS_pd : S.PosDef := hY_pd (1 / 2)
  have hSinv_pd : S_inv.PosDef := hY_pd (-1 / 2)
  have hS_herm : S.IsHermitian := hS_pd.posSemidef.isHermitian
  have hSinv_herm : S_inv.IsHermitian := hSinv_pd.posSemidef.isHermitian
  have hSSinv : S * S_inv = 1 := by dsimp only [S, S_inv]; rw [hY_mul]; norm_num [hY_zero]
  have hSinvS : S_inv * S = 1 := by dsimp only [S, S_inv]; rw [hY_mul]; norm_num [hY_zero]
  have hSS : S * S = Y := by
    dsimp only [S]
    rw [psdRpow_half_eq_sqrt Y hY.posSemidef]
    exact CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  let M := S_inv * X * S_inv
  have hM_pd : M.PosDef := by
    have hM_psd : M.PosSemidef := by
      have : M = S_inv * X * S_invᴴ := by dsimp only [M]; rw [hSinv_herm.eq]
      rw [this]; exact hX.posSemidef.mul_mul_conjTranspose_same S_inv
    rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hM_psd]
    obtain ⟨X_inv, hX_inv⟩ := hX.isUnit.exists_left_inv
    have hM_inv : (S * X_inv * S) * M = 1 := by
      dsimp only [M]
      calc (S * X_inv * S) * (S_inv * X * S_inv)
          = S * X_inv * (S * S_inv) * X * S_inv := by simp [Matrix.mul_assoc]
        _ = S * (X_inv * X) * S_inv := by rw [hSSinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hX_inv, Matrix.mul_one, hSSinv]
    intro u v huv
    have h := congr_arg (S * X_inv * S).mulVec huv
    simpa [Matrix.mulVec_mulVec, hM_inv] using h
  let R := CFC.sqrt M
  have hR_pd : R.PosDef := by
    dsimp only [R]; rw [← psdRpow_half_eq_sqrt M hM_pd.posSemidef]
    exact (posDef_psdRpow_props hM_pd).1 (1 / 2)
  have hR_herm : R.IsHermitian := hR_pd.posSemidef.isHermitian
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM_pd.posSemidef.nonneg
  let E := S * R * S
  have hE_pd : E.PosDef := by
    have hE_psd : E.PosSemidef := by
      have : E = S * R * Sᴴ := by dsimp only [E]; rw [hS_herm.eq]
      rw [this]; exact hR_pd.posSemidef.mul_mul_conjTranspose_same S
    rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hE_psd]
    obtain ⟨R_inv, hR_inv⟩ := hR_pd.isUnit.exists_left_inv
    have hE_inv : (S_inv * R_inv * S_inv) * E = 1 := by
      dsimp only [E]
      calc (S_inv * R_inv * S_inv) * (S * R * S)
          = S_inv * R_inv * (S_inv * S) * R * S := by simp [Matrix.mul_assoc]
        _ = S_inv * (R_inv * R) * S := by rw [hSinvS, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hR_inv, Matrix.mul_one, hSinvS]
    intro u v huv
    have h := congr_arg (S_inv * R_inv * S_inv).mulVec huv
    simpa [Matrix.mulVec_mulVec, hE_inv] using h
  have hblock : (Matrix.fromBlocks X E E Y).PosSemidef := by
    -- Factor `fromBlocks X E E Y = L * Lᴴ` where `L = fromBlocks (S * R) 0 S 0`:
    let L : Matrix (idx ⊕ idx) (idx ⊕ idx) ℂ := Matrix.fromBlocks (S * R) 0 S 0
    have hLL : L * Lᴴ = Matrix.fromBlocks X E E Y := by
      dsimp only [L]
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, add_zero, Matrix.conjTranspose_mul,
        hS_herm.eq, hR_herm.eq, hSS]
      have h1 : (S * R) * (R * S) = X := by
        calc (S * R) * (R * S) = S * (R * R) * S := by simp [Matrix.mul_assoc]
          _ = S * (S_inv * X * S_inv) * S := by rw [hRR]
          _ = (S * S_inv) * X * (S_inv * S) := by simp [Matrix.mul_assoc]
          _ = X := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
      have h2 : (S * R) * S = E := rfl
      have h3 : S * (R * S) = E := by simp [E, Matrix.mul_assoc]
      rw [h1, h2, h3]
    rw [← hLL]
    exact Matrix.posSemidef_self_mul_conjTranspose L
  refine ⟨hE_pd, hblock, ?_⟩
  intro F hF hBF
  let H := S_inv * F * S_inv
  have hH_psd : H.PosSemidef := by
    have : H = S_inv * F * S_invᴴ := by dsimp only [H]; rw [hSinv_herm.eq]
    rw [this]; exact hF.mul_mul_conjTranspose_same S_inv
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  -- Conjugate `fromBlocks X F F Y ≥ 0` by `fromBlocks S_inv 0 0 S_inv`:
  let D_inv : Matrix (idx ⊕ idx) (idx ⊕ idx) ℂ := Matrix.fromBlocks S_inv 0 0 S_inv
  have hD_herm : D_invᴴ = D_inv := by
    dsimp only [D_inv]; rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, hSinv_herm.eq]
  have hBF' : (Matrix.fromBlocks M H H 1).PosSemidef := by
    have h1 := hBF.mul_mul_conjTranspose_same D_inv
    rw [hD_herm] at h1
    have hmul : D_inv * Matrix.fromBlocks X F F Y * D_inv = Matrix.fromBlocks M H H 1 := by
      dsimp only [D_inv]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      have hY1 : S_inv * Y * S_inv = 1 := by
        rw [← hSS]
        calc S_inv * (S * S) * S_inv = (S_inv * S) * (S * S_inv) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hSinvS, hSSinv, Matrix.mul_one]
      rw [hY1]
    rwa [hmul] at h1
  -- Show `H * H ≤ M = R * R` by testing `fromBlocks M H H 1` against `Sum.elim u (-(H *ᵥ u))`:
  have hHH_le : LoewnerLE (H * H) (R * R) := by
    rw [hRR, LoewnerLE]
    have hMH_herm : (M - H * H).IsHermitian := by
      refine hM_pd.posSemidef.isHermitian.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH_herm.eq]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hMH_herm, fun u => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, (herm_quad_im_zero hMH_herm u).symm⟩
    let w : idx ⊕ idx → ℂ := Sum.elim u (-(H *ᵥ u))
    have hw := hBF'.re_dotProduct_nonneg w
    have hmul_w : Matrix.fromBlocks M H H (1 : Matrix idx idx ℂ) *ᵥ w =
        Sum.elim ((M - H * H) *ᵥ u) 0 := by
      ext (i | i)
      · simp only [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Matrix.sub_apply, Matrix.mul_apply,
          mul_neg, Finset.sum_neg_distrib, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [← sub_eq_add_neg]
        congr 1
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      · simp only [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, Matrix.one_apply,
          mul_neg, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact add_neg_cancel (∑ x : idx, H i x * u x)
    have hexp : star w ⬝ᵥ (Matrix.fromBlocks M H H 1 *ᵥ w) =
        star u ⬝ᵥ ((M - H * H) *ᵥ u) := by
      rw [hmul_w]
      simp [w, dotProduct, Fintype.sum_sum_type]
    rw [hexp] at hw
    simpa using hw
  have hH_le_R : LoewnerLE H R := operator_sqrt_monotone hH_psd hR_pd hHH_le
  have hconj := loewnerLE_conjTranspose_mul_mul hH_le_R S
  rw [hS_herm.eq] at hconj
  have hSHS : S * H * S = F := by
    dsimp only [H]
    calc S * (S_inv * F * S_inv) * S = (S * S_inv) * F * (S_inv * S) := by simp [Matrix.mul_assoc]
      _ = F := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
  rwa [hSHS] at hconj

lemma rawGeomMean_mono {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X₁ X₂ Y₁ Y₂ : Matrix idx idx ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    (hX : LoewnerLE X₁ X₂) (hY : LoewnerLE Y₁ Y₂) :
    LoewnerLE (rawGeomMean X₁ Y₁) (rawGeomMean X₂ Y₂) := by
  obtain ⟨hE1_pd, hB1, _⟩ := rawGeomMean_posDef_and_block hX₁ hY₁
  obtain ⟨_, _, hmax2⟩ := rawGeomMean_posDef_and_block hX₂ hY₂
  refine hmax2 hE1_pd.posSemidef ?_
  have hdiff : Matrix.fromBlocks X₂ (rawGeomMean X₁ Y₁) (rawGeomMean X₁ Y₁) Y₂ =
      Matrix.fromBlocks X₁ (rawGeomMean X₁ Y₁) (rawGeomMean X₁ Y₁) Y₁ +
      Matrix.fromBlocks (X₂ - X₁) 0 0 (Y₂ - Y₁) := by
    ext (i | i) (j | j) <;> simp
  rw [hdiff]
  refine hB1.add ?_
  let Sx := CFC.sqrt (X₂ - X₁)
  let Sy := CFC.sqrt (Y₂ - Y₁)
  have hSx_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X₂ - X₁))).isHermitian
  have hSy_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Y₂ - Y₁))).isHermitian
  have hfac : Matrix.fromBlocks (X₂ - X₁) 0 0 (Y₂ - Y₁) =
      (Matrix.fromBlocks Sx 0 0 Sy) * (Matrix.fromBlocks Sx 0 0 Sy)ᴴ := by
    dsimp only [Sx, Sy]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hSx_herm.eq, hSy_herm.eq,
      CFC.sqrt_mul_sqrt_self (X₂ - X₁) hX.nonneg,
      CFC.sqrt_mul_sqrt_self (Y₂ - Y₁) hY.nonneg]
  rw [hfac]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma rawGeomMean_superadd {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X₁ X₂ Y₁ Y₂ : Matrix idx idx ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) :
    LoewnerLE (rawGeomMean X₁ Y₁ + rawGeomMean X₂ Y₂)
      (rawGeomMean (X₁ + X₂) (Y₁ + Y₂)) := by
  obtain ⟨hE1_pd, hB1, _⟩ := rawGeomMean_posDef_and_block hX₁ hY₁
  obtain ⟨hE2_pd, hB2, _⟩ := rawGeomMean_posDef_and_block hX₂ hY₂
  obtain ⟨_, _, hmax⟩ := rawGeomMean_posDef_and_block (hX₁.add hX₂) (hY₁.add hY₂)
  refine hmax (hE1_pd.posSemidef.add hE2_pd.posSemidef) ?_
  have hsum : Matrix.fromBlocks (X₁ + X₂) (rawGeomMean X₁ Y₁ + rawGeomMean X₂ Y₂)
      (rawGeomMean X₁ Y₁ + rawGeomMean X₂ Y₂) (Y₁ + Y₂) =
      Matrix.fromBlocks X₁ (rawGeomMean X₁ Y₁) (rawGeomMean X₁ Y₁) Y₁ +
      Matrix.fromBlocks X₂ (rawGeomMean X₂ Y₂) (rawGeomMean X₂ Y₂) Y₂ := by
    ext (i | i) (j | j) <;> simp
  rw [hsum]
  exact hB1.add hB2

/-- Dyadic weighted geometric mean `X #_{k / 2^m} Y` for `0 ≤ k ≤ 2^m`, defined recursively
without proof arguments: at `m = 0`, `k = 0 ↦ Y` and `k ≥ 1 ↦ X`; at `m + 1`, even `2 j` reuses
depth `m`, and odd `2 j + 1` takes `rawGeomMean` of neighbors `j` and `j + 1`. -/
def dyadicMean {idx : Type*} [Fintype idx] [DecidableEq idx] :
    ℕ → ℕ → Matrix idx idx ℂ → Matrix idx idx ℂ → Matrix idx idx ℂ
  | 0, 0, _X, Y => Y
  | 0, _ + 1, X, _Y => X
  | m + 1, k, X, Y =>
      if k % 2 = 0 then
        dyadicMean m (k / 2) X Y
      else
        rawGeomMean (dyadicMean m (k / 2) X Y) (dyadicMean m (k / 2 + 1) X Y)

lemma dyadicMean_posDef {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X Y : Matrix idx idx ℂ} (hX : X.PosDef) (hY : Y.PosDef) :
    ∀ m k : ℕ, (dyadicMean m k X Y).PosDef
  | 0, 0 => hY
  | 0, _ + 1 => hX
  | m + 1, k => by
      unfold dyadicMean
      split_ifs with heven
      · exact dyadicMean_posDef hX hY m (k / 2)
      · exact (rawGeomMean_posDef_and_block
          (dyadicMean_posDef hX hY m (k / 2))
          (dyadicMean_posDef hX hY m (k / 2 + 1))).1

lemma dyadicMean_mono {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X₁ X₂ Y₁ Y₂ : Matrix idx idx ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    (hX : LoewnerLE X₁ X₂) (hY : LoewnerLE Y₁ Y₂) :
    ∀ m k : ℕ, LoewnerLE (dyadicMean m k X₁ Y₁) (dyadicMean m k X₂ Y₂)
  | 0, 0 => hY
  | 0, _ + 1 => hX
  | m + 1, k => by
      unfold dyadicMean
      split_ifs with heven
      · exact dyadicMean_mono hX₁ hX₂ hY₁ hY₂ hX hY m (k / 2)
      · exact rawGeomMean_mono
          (dyadicMean_posDef hX₁ hY₁ m (k / 2))
          (dyadicMean_posDef hX₂ hY₂ m (k / 2))
          (dyadicMean_posDef hX₁ hY₁ m (k / 2 + 1))
          (dyadicMean_posDef hX₂ hY₂ m (k / 2 + 1))
          (dyadicMean_mono hX₁ hX₂ hY₁ hY₂ hX hY m (k / 2))
          (dyadicMean_mono hX₁ hX₂ hY₁ hY₂ hX hY m (k / 2 + 1))

lemma dyadicMean_superadd {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X₁ X₂ Y₁ Y₂ : Matrix idx idx ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) :
    ∀ m k : ℕ, LoewnerLE (dyadicMean m k X₁ Y₁ + dyadicMean m k X₂ Y₂)
      (dyadicMean m k (X₁ + X₂) (Y₁ + Y₂))
  | 0, 0 => loewnerLE_refl (Y₁ + Y₂)
  | 0, _ + 1 => loewnerLE_refl (X₁ + X₂)
  | m + 1, k => by
      unfold dyadicMean
      split_ifs with heven
      · exact dyadicMean_superadd hX₁ hX₂ hY₁ hY₂ m (k / 2)
      · have h1 := dyadicMean_superadd hX₁ hX₂ hY₁ hY₂ m (k / 2)
        have h2 := dyadicMean_superadd hX₁ hX₂ hY₁ hY₂ m (k / 2 + 1)
        have hsup := rawGeomMean_superadd
          (dyadicMean_posDef hX₁ hY₁ m (k / 2))
          (dyadicMean_posDef hX₂ hY₂ m (k / 2))
          (dyadicMean_posDef hX₁ hY₁ m (k / 2 + 1))
          (dyadicMean_posDef hX₂ hY₂ m (k / 2 + 1))
        have hmon := rawGeomMean_mono
          ((dyadicMean_posDef hX₁ hY₁ m (k / 2)).add (dyadicMean_posDef hX₂ hY₂ m (k / 2)))
          (dyadicMean_posDef (hX₁.add hX₂) (hY₁.add hY₂) m (k / 2))
          ((dyadicMean_posDef hX₁ hY₁ m (k / 2 + 1)).add (dyadicMean_posDef hX₂ hY₂ m (k / 2 + 1)))
          (dyadicMean_posDef (hX₁.add hX₂) (hY₁.add hY₂) m (k / 2 + 1))
          h1 h2
        exact loewnerLE_trans hsup hmon

/-- Value of `rawGeomMean` on simultaneously unitarily diagonalized positive definite matrices. -/
lemma rawGeomMean_commuting_unitary_diag {idx : Type*} [Fintype idx] [DecidableEq idx]
    {U : Matrix idx idx ℂ} (hU : U ∈ Matrix.unitaryGroup idx ℂ)
    {dx dy : idx → ℝ} (hdx : ∀ i, 0 < dx i) (hdy : ∀ i, 0 < dy i) :
    rawGeomMean (U * diagonal (fun i => (dx i : ℂ)) * Uᴴ)
        (U * diagonal (fun i => (dy i : ℂ)) * Uᴴ) =
      U * diagonal (fun i => ((Real.sqrt (dx i * dy i) : ℝ) : ℂ)) * Uᴴ := by
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hmatRpow_diag : ∀ (d : idx → ℝ), (∀ i, 0 < d i) → ∀ (s : ℝ),
      matRpow (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) s =
        U * diagonal (fun i => (((d i) ^ s : ℝ) : ℂ)) * Uᴴ := by
    intro d hd s
    have hpsd : (U * diagonal (fun i => (d i : ℂ)) * Uᴴ).PosSemidef := by
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; exact_mod_cast le_of_lt (hd i)
    rw [matRpow_eq_psdRpow hpsd s, psdRpow_eq_of_unitary_diag hpsd hU d rfl s]
    congr 2; refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => by simp [hd i]
  have hmul3 : ∀ (a b c : idx → ℝ),
      (U * diagonal (fun i => (a i : ℂ)) * Uᴴ) *
      (U * diagonal (fun i => (b i : ℂ)) * Uᴴ) *
      (U * diagonal (fun i => (c i : ℂ)) * Uᴴ) =
      U * diagonal (fun i => ((a i * b i * c i : ℝ) : ℂ)) * Uᴴ := by
    intro a b c
    have h1 : (U * diagonal (fun i => (a i : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => (b i : ℂ)) * Uᴴ) =
        U * (diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (b i : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have h2 : (U * diagonal (fun i => (a i : ℂ) * (b i : ℂ)) * Uᴴ) *
        (U * diagonal (fun i => (c i : ℂ)) * Uᴴ) =
        U * (diagonal (fun i => (a i : ℂ) * (b i : ℂ)) * diagonal (fun i => (c i : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [h2, Matrix.diagonal_mul_diagonal]
    congr 2
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => by push_cast; rfl
  unfold rawGeomMean
  rw [hmatRpow_diag dy hdy (1 / 2), hmatRpow_diag dy hdy (-1 / 2), hmul3]
  have hinner_pos : ∀ i, 0 < (dy i) ^ (-1 / 2 : ℝ) * dx i * (dy i) ^ (-1 / 2 : ℝ) :=
    fun i => mul_pos (mul_pos (Real.rpow_pos_of_pos (hdy i) _) (hdx i))
      (Real.rpow_pos_of_pos (hdy i) _)
  rw [hmatRpow_diag _ hinner_pos (1 / 2), hmul3]
  congr 2
  refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
  congr 1
  have h1 : (dy i) ^ (-1 / 2 : ℝ) * dx i * (dy i) ^ (-1 / 2 : ℝ) = dx i * (dy i) ^ (-1 : ℝ) := by
    calc (dy i) ^ (-1 / 2 : ℝ) * dx i * (dy i) ^ (-1 / 2 : ℝ)
        = dx i * ((dy i) ^ (-1 / 2 : ℝ) * (dy i) ^ (-1 / 2 : ℝ)) := by ring
      _ = dx i * (dy i) ^ (-1 : ℝ) := by
          rw [← Real.rpow_add (hdy i)]; norm_num
  rw [h1, Real.mul_rpow (le_of_lt (hdx i)) (Real.rpow_nonneg (le_of_lt (hdy i)) _),
    ← Real.rpow_mul (le_of_lt (hdy i))]
  have hexp : (-1 : ℝ) * (1 / 2 : ℝ) = -1 / 2 := by ring
  rw [hexp]
  calc (dy i) ^ (1 / 2 : ℝ) * ((dx i) ^ (1 / 2 : ℝ) * (dy i) ^ (-1 / 2 : ℝ)) * (dy i) ^ (1 / 2 : ℝ)
      = (dx i) ^ (1 / 2 : ℝ) *
          (((dy i) ^ (1 / 2 : ℝ) * (dy i) ^ (-1 / 2 : ℝ)) * (dy i) ^ (1 / 2 : ℝ)) := by ring
    _ = (dx i) ^ (1 / 2 : ℝ) * (dy i) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add (hdy i)]
        have hzero : (1 / 2 : ℝ) + (-1 / 2 : ℝ) = 0 := by ring
        rw [hzero, Real.rpow_zero, one_mul]
    _ = (dx i * dy i) ^ (1 / 2 : ℝ) :=
        (Real.mul_rpow (le_of_lt (hdx i)) (le_of_lt (hdy i))).symm
    _ = Real.sqrt (dx i * dy i) := (Real.sqrt_eq_rpow _).symm

/-- Exact closed form of `dyadicMean m k` on simultaneously unitarily diagonalized positive
definite matrices for all `0 ≤ k ≤ 2^m`. -/
lemma dyadicMean_commuting_unitary_diag {idx : Type*} [Fintype idx] [DecidableEq idx]
    {U : Matrix idx idx ℂ} (hU : U ∈ Matrix.unitaryGroup idx ℂ)
    {dx dy : idx → ℝ} (hdx : ∀ i, 0 < dx i) (hdy : ∀ i, 0 < dy i) :
    ∀ (m k : ℕ), k ≤ 2 ^ m →
      dyadicMean m k (U * diagonal (fun i => (dx i : ℂ)) * Uᴴ)
          (U * diagonal (fun i => (dy i : ℂ)) * Uᴴ) =
        U * diagonal (fun i =>
          (((dx i) ^ ((k : ℝ) / (2 : ℝ) ^ m) *
            (dy i) ^ (1 - (k : ℝ) / (2 : ℝ) ^ m) : ℝ) : ℂ)) * Uᴴ
  | 0, k, hk => by
      have hk01 : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases hk01 with rfl | rfl
      · simp [dyadicMean]
      · simp [dyadicMean]
  | m + 1, k, hk => by
      unfold dyadicMean
      split_ifs with heven
      · have hk2_le : k / 2 ≤ 2 ^ m := by rw [pow_succ] at hk; omega
        rw [dyadicMean_commuting_unitary_diag hU hdx hdy m (k / 2) hk2_le]
        have hk_eq : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) := by
          have : k = 2 * (k / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)).symm
          exact_mod_cast this
        have hfrac : (k : ℝ) / (2 : ℝ) ^ (m + 1) = ((k / 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          rw [hk_eq, pow_succ, mul_comm ((2 : ℝ) ^ m) 2]
          field_simp
        simp_rw [hfrac]
      · have hk2_add1_le : k / 2 + 1 ≤ 2 ^ m := by rw [pow_succ] at hk; omega
        have hk2_le : k / 2 ≤ 2 ^ m := le_trans (Nat.le_succ _) hk2_add1_le
        let t₀ := ((k / 2 : ℕ) : ℝ) / (2 : ℝ) ^ m
        let t₁ := ((k / 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
        rw [dyadicMean_commuting_unitary_diag hU hdx hdy m (k / 2) hk2_le,
            dyadicMean_commuting_unitary_diag hU hdx hdy m (k / 2 + 1) hk2_add1_le,
            rawGeomMean_commuting_unitary_diag hU
              (fun i => mul_pos (Real.rpow_pos_of_pos (hdx i) _) (Real.rpow_pos_of_pos (hdy i) _))
              (fun i => mul_pos (Real.rpow_pos_of_pos (hdx i) _) (Real.rpow_pos_of_pos (hdy i) _))]
        congr 2
        refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
        congr 1
        have hk_odd : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + 1 := by
          have hmod : k % 2 = 1 := by omega
          have : k = 2 * (k / 2) + 1 := by omega
          exact_mod_cast this
        have hmid : (t₀ + t₁) / 2 = (k : ℝ) / (2 : ℝ) ^ (m + 1) := by
          dsimp only [t₀, t₁]
          rw [hk_odd, pow_succ]
          push_cast
          field_simp
          ring
        have hprod : (dx i ^ t₀ * dy i ^ (1 - t₀)) * (dx i ^ t₁ * dy i ^ (1 - t₁)) =
            (dx i ^ ((t₀ + t₁) / 2) * dy i ^ (1 - (t₀ + t₁) / 2)) ^ 2 := by
          calc (dx i ^ t₀ * dy i ^ (1 - t₀)) * (dx i ^ t₁ * dy i ^ (1 - t₁))
              = (dx i ^ t₀ * dx i ^ t₁) * (dy i ^ (1 - t₀) * dy i ^ (1 - t₁)) := by ring
            _ = dx i ^ (t₀ + t₁) * dy i ^ ((1 - t₀) + (1 - t₁)) := by
                rw [← Real.rpow_add (hdx i), ← Real.rpow_add (hdy i)]
            _ = (dx i ^ ((t₀ + t₁) / 2)) ^ (2 : ℕ) *
                  (dy i ^ (1 - (t₀ + t₁) / 2)) ^ (2 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_natCast,
                  ← Real.rpow_mul (le_of_lt (hdx i)), ← Real.rpow_mul (le_of_lt (hdy i))]
                congr 2 <;> (push_cast; ring)
            _ = (dx i ^ ((t₀ + t₁) / 2) * dy i ^ (1 - (t₀ + t₁) / 2)) ^ 2 := (mul_pow _ _ 2).symm
        rw [hprod, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (le_of_lt (hdx i)) _)
          (Real.rpow_nonneg (le_of_lt (hdy i)) _)), hmid]

/-! ## 3. Limit Passage to Real `t ∈ (0, 1)`, Operator Monotonicity of `u^t`, and Petz DPI -/

/-- Entrywise dyadic convergence `(dyadicMean m ⌊t * 2^m⌋₊ X Y) i j → ...` for commuting
unitarily diagonalized positive definite matrices and any `t ∈ (0, 1)`. -/
private lemma tendsto_dyadic_ratio {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ m : ℕ, Nat.floor (t * (2 : ℝ) ^ m) ≤ 2 ^ m) ∧
    Filter.Tendsto (fun m : ℕ => (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m)
      Filter.atTop (nhds t) := by
  constructor
  · intro m
    have hle : t * (2 : ℝ) ^ m ≤ ((2 ^ m : ℕ) : ℝ) := by
      push_cast
      exact mul_le_of_le_one_left (pow_nonneg zero_le_two m) (le_of_lt ht.2)
    exact Nat.floor_le_of_le hle
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have h_half : Filter.Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at h_half
    obtain ⟨N, hN⟩ := h_half ε hε
    refine ⟨N, fun m hm => ?_⟩
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos two_pos m
    have hlo : (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) ≤ t * (2 : ℝ) ^ m :=
      Nat.floor_le (mul_nonneg (le_of_lt ht.1) (le_of_lt h2m_pos))
    have hhi : t * (2 : ℝ) ^ m < (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hdiff_nn : 0 ≤ t - (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m := by
      rw [sub_nonneg, div_le_iff₀ h2m_pos]; exact hlo
    have hdiff_lt : t - (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m < ((1 / 2 : ℝ) ^ m) := by
      have h1 : t - (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m < 1 / (2 : ℝ) ^ m := by
        rw [sub_lt_iff_lt_add', ← add_div, lt_div_iff₀ h2m_pos]; linarith
      rwa [_root_.one_div_pow]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hdiff_nn]
    have hNm := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m)] at hNm
    exact lt_trans hdiff_lt hNm

/-- Regularization convergence: for `M.PosSemidef` and `t > 0`, as `k → ∞` with
`ε_k = 1 / (k + 1) > 0`, every entry `(psdRpow (M + ε_k • 1) _ t) i j` converges to
`(psdRpow M hM t) i j`, and `(M + ε_k • 1).PosDef`. -/
private lemma posDef_add_pos_smul_one {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + (ε : ℂ) • (1 : Matrix idx idx ℂ)).PosDef := by
  have h1 : ((ε : ℂ) • (1 : Matrix idx idx ℂ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        RCLike.star_def, Complex.conj_ofReal]
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        star_dotProduct_self_eq_sum_norm_sq]
      norm_cast
      have hsum_pos : 0 < ∑ i : idx, ‖x i‖ ^ 2 := by
        by_contra hle
        have h0 : ∑ i : idx, ‖x i‖ ^ 2 = 0 :=
          le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ => sq_nonneg _)
        have : star x ⬝ᵥ x = 0 := by rw [star_dotProduct_self_eq_sum_norm_sq, h0, Complex.ofReal_zero]
        exact hx ((star_dotProduct_self_eq_zero_iff x).mp this)
      exact mul_pos hε hsum_pos
  rw [add_comm]
  exact h1.add_posSemidef hM

private lemma tendsto_sum_finset {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a => ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s' hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s')).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma mul_diagonal_mul_conjTranspose_apply {idx₁ idx₂ : Type*}
    [Fintype idx₂] [DecidableEq idx₂]
    (A B : Matrix idx₁ idx₂ ℂ) (d : idx₂ → ℂ) (i j : idx₁) :
    (A * diagonal d * Bᴴ) i j = ∑ r : idx₂, A i r * d r * star (B j r) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hbr; simp [hbr]
  · intro hm; exact False.elim (hm (Finset.mem_univ r))

private lemma tendsto_psdRpow_reg_entry {idx : Type*} [Fintype idx] [DecidableEq idx]
    {M : Matrix idx idx ℂ} (hM : M.PosSemidef) {t : ℝ} (ht : 0 < t) (i j : idx) :
    Filter.Tendsto
      (fun k : ℕ =>
        psdRpow (M + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1)
          (posDef_add_pos_smul_one hM (by positivity)).posSemidef t i j)
      Filter.atTop
      (nhds (psdRpow M hM t i j)) := by
  let hH := hM.isHermitian
  have hU : (hH.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
    hH.eigenvectorUnitary.2
  have hUU' : (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hU
  have hspec : M = (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
      diagonal (fun r => ((hH.eigenvalues r : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
    have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
  obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
  have hev_nn : ∀ r : idx, 0 ≤ ev r := by rw [hev]; exact hM.eigenvalues_nonneg
  obtain ⟨U, hU_eq⟩ : ∃ U : Matrix idx idx ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
  rw [← hev, ← hU_eq] at hspec
  rw [← hU_eq] at hU hUU'
  have hone : (1 : Matrix idx idx ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
  have hspec_k : ∀ k : ℕ, M + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1 =
      U * diagonal (fun r => ((ev r + 1 / ((k : ℝ) + 1) : ℝ) : ℂ)) * Uᴴ := by
    intro k
    conv_lhs => rw [hspec, hone]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  have hrpow_M : psdRpow M hM t =
      U * diagonal (fun r => ((if 0 < ev r then (ev r) ^ t else 0 : ℝ) : ℂ)) * Uᴴ :=
    psdRpow_eq_of_unitary_diag hM hU ev hspec t
  have hrpow_k : ∀ k : ℕ,
      psdRpow (M + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1)
        (posDef_add_pos_smul_one hM (by positivity)).posSemidef t =
      U * diagonal (fun r => (((ev r + 1 / ((k : ℝ) + 1)) ^ t : ℝ) : ℂ)) * Uᴴ := by
    intro k
    rw [psdRpow_eq_of_unitary_diag _ hU _ (hspec_k k) t]
    congr 2; refine Matrix.diagonal_eq_diagonal_iff.mpr fun r => ?_
    have hpos : 0 < ev r + 1 / ((k : ℝ) + 1) :=
      add_pos_of_nonneg_of_pos (hev_nn r) (by positivity)
    simp only [hpos, ↓reduceIte]
  simp_rw [hrpow_k, hrpow_M, mul_diagonal_mul_conjTranspose_apply]
  refine tendsto_sum_finset _ fun r _ => ?_
  refine (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
  refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
  have h_inv0 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_add : Filter.Tendsto (fun k : ℕ => ev r + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (ev r)) := by
    simpa only [add_zero] using tendsto_const_nhds.add h_inv0
  have h_rpow : Filter.Tendsto (fun k : ℕ => (ev r + 1 / ((k : ℝ) + 1)) ^ t)
      Filter.atTop (nhds ((ev r) ^ t)) :=
    (Real.continuousAt_rpow_const (ev r) t (Or.inr (le_of_lt ht))).tendsto.comp h_add
  have hval : (if 0 < ev r then (ev r) ^ t else 0) = (ev r) ^ t := by
    by_cases hpos : 0 < ev r
    · simp [hpos]
    · have h0 : ev r = 0 := le_antisymm (not_lt.mp hpos) (hev_nn r)
      simp [h0, Real.zero_rpow ht.ne']
  rwa [hval]

/-- **Loewner-Heinz Operator Monotonicity (`u ↦ u^t` for `t ∈ (0, 1)`)**:
If `0 ≤ X ≤ Y` and `t ∈ (0, 1)`, then `psdRpow X hX t ≤ psdRpow Y hY t`. -/
theorem psdRpow_mono_of_loewnerLE {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X Y : Matrix idx idx ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hXY : LoewnerLE X Y) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    LoewnerLE (psdRpow X hX t) (psdRpow Y hY t) := by
  -- Step 1: prove for `PosDef` via dyadic approximation `q_m → t`:
  have h_posDef : ∀ {A B : Matrix idx idx ℂ} (hA : A.PosDef) (hB : B.PosDef),
      LoewnerLE A B →
      LoewnerLE (psdRpow A hA.posSemidef t) (psdRpow B hB.posSemidef t) := by
    intro A B hA hB hAB
    obtain ⟨hfl_le, hfl_tend⟩ := tendsto_dyadic_ratio ht
    have hHerm : (psdRpow B hB.posSemidef t - psdRpow A hA.posSemidef t).IsHermitian :=
      (psdRpow_posSemidef B hB.posSemidef t).isHermitian.sub
        (psdRpow_posSemidef A hA.posSemidef t).isHermitian
    rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, (herm_quad_im_zero hHerm v).symm⟩
    -- Show `dyadicMean m (⌊t * 2^m⌋₊) M 1 → psdRpow M _ t` entrywise for any `M.PosDef`:
    have h_dyad_tend : ∀ {M : Matrix idx idx ℂ} (hM : M.PosDef) (i j : idx),
        Filter.Tendsto
          (fun m : ℕ => dyadicMean m (Nat.floor (t * (2 : ℝ) ^ m)) M 1 i j)
          Filter.atTop (nhds (psdRpow M hM.posSemidef t i j)) := by
      intro M hM i j
      let hH := hM.posSemidef.isHermitian
      have hU : (hH.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
        hH.eigenvectorUnitary.2
      have hUU' : (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
          (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ = 1 :=
        Unitary.mul_star_self_of_mem hU
      have hspec : M = (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
          diagonal (fun r => ((hH.eigenvalues r : ℝ) : ℂ)) *
          (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
        have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
      obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
      have hev_pos : ∀ r : idx, 0 < ev r := by
        intro r; rw [hev]; exact posDef_eigenvalues_pos hM r
      obtain ⟨U, hU_eq⟩ : ∃ U : Matrix idx idx ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
      rw [← hev, ← hU_eq] at hspec
      rw [← hU_eq] at hU hUU'
      have hone : (1 : Matrix idx idx ℂ) = U * diagonal (fun _ => ((1 : ℝ) : ℂ)) * Uᴴ := by
        simp [Matrix.diagonal_one, hUU']
      have h_eq_m : ∀ m : ℕ, dyadicMean m (Nat.floor (t * (2 : ℝ) ^ m)) M 1 =
          U * diagonal (fun r =>
            (((ev r) ^ ((Nat.floor (t * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m) : ℝ) : ℂ)) * Uᴴ := by
        intro m
        conv_lhs => rw [hspec, hone]
        rw [dyadicMean_commuting_unitary_diag hU hev_pos (fun _ => zero_lt_one) m _ (hfl_le m)]
        congr 2; refine Matrix.diagonal_eq_diagonal_iff.mpr fun r => ?_
        simp [Real.one_rpow]
      have h_eq_t : psdRpow M hM.posSemidef t =
          U * diagonal (fun r => (((ev r) ^ t : ℝ) : ℂ)) * Uᴴ := by
        rw [psdRpow_eq_of_unitary_diag hM.posSemidef hU ev hspec t]
        congr 2; refine Matrix.diagonal_eq_diagonal_iff.mpr fun r => by simp [hev_pos r]
      simp_rw [h_eq_m, h_eq_t, mul_diagonal_mul_conjTranspose_apply]
      refine tendsto_sum_finset _ fun r _ => ?_
      refine (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      simp_rw [Real.rpow_def_of_pos (hev_pos r)]
      exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hfl_tend)
    have h1_pd : (1 : Matrix idx idx ℂ).PosDef := Matrix.PosDef.one
    have h_quad_nn : ∀ m : ℕ,
        0 ≤ (star v ⬝ᵥ ((dyadicMean m (Nat.floor (t * (2 : ℝ) ^ m)) B 1 -
          dyadicMean m (Nat.floor (t * (2 : ℝ) ^ m)) A 1) *ᵥ v)).re := by
      intro m
      exact (dyadicMean_mono hA hB h1_pd h1_pd hAB (loewnerLE_refl 1) m _).re_dotProduct_nonneg v
    have h_quad_tend : Filter.Tendsto
        (fun m : ℕ => (star v ⬝ᵥ ((dyadicMean m (Nat.floor (t * (2 : ℝ) ^ m)) B 1 -
          dyadicMean m (Nat.floor (t * (2 : ℝ) ^ m)) A 1) *ᵥ v)).re)
        Filter.atTop
        (nhds ((star v ⬝ᵥ ((psdRpow B hB.posSemidef t - psdRpow A hA.posSemidef t) *ᵥ v)).re)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Complex.re_sum]
      refine tendsto_sum_finset _ fun i _ => ?_
      refine (Complex.continuous_re.continuousAt.tendsto.comp ?_)
      refine tendsto_const_nhds.mul (tendsto_sum_finset _ fun j _ => ?_)
      exact ((h_dyad_tend hB i j).sub (h_dyad_tend hA i j)).mul tendsto_const_nhds
    exact ge_of_tendsto h_quad_tend (Filter.Eventually.of_forall h_quad_nn)
  -- Step 2: pass `ε_k = 1 / (k + 1) → 0`:
  have hHerm : (psdRpow Y hY t - psdRpow X hX t).IsHermitian :=
    (psdRpow_posSemidef Y hY t).isHermitian.sub (psdRpow_posSemidef X hX t).isHermitian
  rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  rw [Complex.le_def]
  refine ⟨?_, (herm_quad_im_zero hHerm v).symm⟩
  have h_quad_nn : ∀ k : ℕ,
      0 ≤ (star v ⬝ᵥ ((psdRpow (Y + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1)
          (posDef_add_pos_smul_one hY (by positivity)).posSemidef t -
        psdRpow (X + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1)
          (posDef_add_pos_smul_one hX (by positivity)).posSemidef t) *ᵥ v)).re := by
    intro k
    have hXY_k : LoewnerLE (X + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1)
        (Y + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1) :=
      loewnerLE_add hXY (loewnerLE_refl _)
    exact (h_posDef (posDef_add_pos_smul_one hX (by positivity))
      (posDef_add_pos_smul_one hY (by positivity)) hXY_k).re_dotProduct_nonneg v
  have h_quad_tend : Filter.Tendsto
      (fun k : ℕ => (star v ⬝ᵥ ((psdRpow (Y + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1)
          (posDef_add_pos_smul_one hY (by positivity)).posSemidef t -
        psdRpow (X + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • 1)
          (posDef_add_pos_smul_one hX (by positivity)).posSemidef t) *ᵥ v)).re)
      Filter.atTop
      (nhds ((star v ⬝ᵥ ((psdRpow Y hY t - psdRpow X hX t) *ᵥ v)).re)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Complex.re_sum]
    refine tendsto_sum_finset _ fun i _ => ?_
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    refine tendsto_const_nhds.mul (tendsto_sum_finset _ fun j _ => ?_)
    exact ((tendsto_psdRpow_reg_entry hY ht.1 i j).sub
      (tendsto_psdRpow_reg_entry hX ht.1 i j)).mul tendsto_const_nhds
  exact ge_of_tendsto h_quad_tend (Filter.Eventually.of_forall h_quad_nn)

/-- Order-reversing monotonicity of matrix inversion on `PosDef`:
`0 < A ≤ B ⟹ B^{-1} ≤ A^{-1}` (`psdRpow B _ (-1) ≤ psdRpow A _ (-1)`). -/
lemma psdRpow_neg_one_antitone {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.PosDef) (hB : B.PosDef) (hAB : LoewnerLE A B) :
    LoewnerLE (psdRpow B hB.posSemidef (-1)) (psdRpow A hA.posSemidef (-1)) := by
  obtain ⟨hA_pd, hA_mul, hA_zero⟩ := posDef_psdRpow_props hA
  obtain ⟨hB_pd, hB_mul, hB_zero⟩ := posDef_psdRpow_props hB
  let SA := psdRpow A hA.posSemidef (1 / 2)
  let SA_inv := psdRpow A hA.posSemidef (-1 / 2)
  let B_inv := psdRpow B hB.posSemidef (-1)
  have hSA_herm := (hA_pd (1 / 2)).posSemidef.isHermitian
  have hSAinv_herm := (hA_pd (-1 / 2)).posSemidef.isHermitian
  -- Conjugate `A ≤ B` by `SA_inv` to get `1 ≤ SA_inv * B * SA_inv`:
  have h1_le : LoewnerLE 1 (SA_inv * B * SA_inv) := by
    have h := loewnerLE_conjTranspose_mul_mul hAB SA_inv
    rw [hSAinv_herm.eq] at h
    have hSAA : SA_inv * A * SA_inv = 1 := by
      have hA1 : A = psdRpow A hA.posSemidef 1 := by
        have := hA_mul (1 / 2) (1 / 2)
        rw [psdRpow_half_eq_sqrt A hA.posSemidef,
          CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg] at this
        norm_num at this
        exact this
      conv_lhs => rw [hA1]
      dsimp only [SA_inv]; rw [hA_mul, hA_mul]; norm_num [hA_zero]
    rwa [hSAA] at h
  -- `(SA * B_inv * SA)` is the inverse of `(SA_inv * B * SA_inv) ≥ 1`, so its eigenvalues are `≤ 1`!
  let M := SA_inv * B * SA_inv
  let M_inv := SA * B_inv * SA
  have hMinv_psd : M_inv.PosSemidef := by
    have : M_inv = SA * B_inv * SAᴴ := by dsimp only [M_inv]; rw [hSA_herm.eq]
    rw [this]; exact (hB_pd (-1)).posSemidef.mul_mul_conjTranspose_same SA
  have hBBinv : B * B_inv = 1 := by
    have hB1 : B = psdRpow B hB.posSemidef 1 := by
      have := hB_mul (1 / 2) (1 / 2)
      rw [psdRpow_half_eq_sqrt B hB.posSemidef,
        CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg] at this
      norm_num at this
      exact this
    conv_lhs => rw [hB1]; dsimp only [B_inv]; rw [hB_mul]; norm_num [hB_zero]
  have hSA_cancel : SA_inv * SA = 1 := by dsimp only [SA_inv, SA]; rw [hA_mul]; norm_num [hA_zero]
  have hSA_cancel' : SA * SA_inv = 1 := by dsimp only [SA_inv, SA]; rw [hA_mul]; norm_num [hA_zero]
  have hM_mul : M * M_inv = 1 := by
    dsimp only [M, M_inv]
    calc (SA_inv * B * SA_inv) * (SA * B_inv * SA)
        = SA_inv * B * (SA_inv * SA) * B_inv * SA := by simp [Matrix.mul_assoc]
      _ = SA_inv * (B * B_inv) * SA := by rw [hSA_cancel, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hBBinv, Matrix.mul_one, hSA_cancel]
  -- Using `operator_sqrt_monotone`: `(M_inv)^2 ≤ 1` follows from `M_inv * 1 * M_inv ≤ M_inv * M * M_inv = M_inv`, wait:
  -- `loewnerLE_conjTranspose_mul_mul h1_le M_inv` gives `M_inv * M_inv ≤ M_inv * M * M_inv = M_inv`!
  -- Even simpler: every eigenvalue `μ` of `M_inv` satisfies `μ ≤ 1` because `M *ᵥ v = μ⁻¹ v`!
  have hMinv_sq_le : LoewnerLE (M_inv * M_inv) (M_inv * 1) := by
    have h := loewnerLE_conjTranspose_mul_mul h1_le M_inv
    rw [hMinv_psd.isHermitian.eq, Matrix.mul_one] at h
    have hMMM : M_inv * M * M_inv = M_inv := by
      have hcomm : M_inv * M = 1 := by
        dsimp only [M, M_inv]
        have hBinvB : B_inv * B = 1 := by
          have hB1 : B = psdRpow B hB.posSemidef 1 := by
            have := hB_mul (1 / 2) (1 / 2)
            rw [psdRpow_half_eq_sqrt B hB.posSemidef,
              CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg] at this
            norm_num at this
            exact this
          calc B_inv * B = B_inv * psdRpow B hB.posSemidef 1 := by conv_lhs => rhs; rw [hB1]
            _ = 1 := by dsimp only [B_inv]; rw [hB_mul]; norm_num [hB_zero]
        calc (SA * B_inv * SA) * (SA_inv * B * SA_inv)
            = SA * B_inv * (SA * SA_inv) * B * SA_inv := by simp [Matrix.mul_assoc]
          _ = SA * (B_inv * B) * SA_inv := by rw [hSA_cancel', Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = 1 := by rw [hBinvB, Matrix.mul_one, hSA_cancel']
      rw [hcomm, Matrix.one_mul]
    rw [hMMM] at h
    simpa only [Matrix.mul_one] using h
  -- From `M_inv * M_inv ≤ M_inv`, every eigenvalue `μ ≥ 0` of `M_inv` satisfies `μ^2 ≤ μ ⟹ μ ≤ 1`:
  have hMinv_le1 : LoewnerLE M_inv 1 := by
    let hH := hMinv_psd.isHermitian
    let U : Matrix idx idx ℂ := hH.eigenvectorUnitary
    have hU_mem : U ∈ Matrix.unitaryGroup idx ℂ := hH.eigenvectorUnitary.2
    have hUU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU_mem
    have hspec : M_inv = U * diagonal (Complex.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
    have hone : (1 : Matrix idx idx ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
    have hev_le1 : ∀ i : idx, hH.eigenvalues i ≤ 1 := by
      intro i
      let b := (hH.eigenvectorBasis i).ofLp
      have hb_norm : star b ⬝ᵥ b = 1 := by
        have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h; simpa using h
      have hMb : M_inv *ᵥ b = ((hH.eigenvalues i : ℝ) : ℂ) • b := hH.mulVec_eigenvectorBasis i
      have hMMb : (M_inv * M_inv) *ᵥ b = (((hH.eigenvalues i) ^ 2 : ℝ) : ℂ) • b := by
        rw [← Matrix.mulVec_mulVec, hMb, Matrix.mulVec_smul, hMb, smul_smul]
        congr 1; push_cast; ring
      have hq := hMinv_sq_le.re_dotProduct_nonneg b
      rw [Matrix.mul_one] at hq
      change 0 ≤ (star b ⬝ᵥ ((M_inv - M_inv * M_inv) *ᵥ b)).re at hq
      rw [Matrix.sub_mulVec, dotProduct_sub, hMb, hMMb, dotProduct_smul, dotProduct_smul,
        hb_norm, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_re] at hq
      nlinarith [hMinv_psd.eigenvalues_nonneg i]
    obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
    have hev_le1' : ∀ i, ev i ≤ 1 := by rw [hev]; exact hev_le1
    rw [← hev] at hspec
    rw [LoewnerLE]
    have hdiff : (1 : Matrix idx idx ℂ) - M_inv =
        U * diagonal (fun i => ((1 - ev i : ℝ) : ℂ)) * Uᴴ := by
      rw [hone, hspec, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiff]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact_mod_cast sub_nonneg.mpr (hev_le1' i)
  -- Conjugate `M_inv ≤ 1` by `SA_inv`:
  have hconj := loewnerLE_conjTranspose_mul_mul hMinv_le1 SA_inv
  rw [hSAinv_herm.eq, Matrix.mul_one] at hconj
  have hLHS : SA_inv * M_inv * SA_inv = B_inv := by
    dsimp only [M_inv]
    calc SA_inv * (SA * B_inv * SA) * SA_inv
        = (SA_inv * SA) * B_inv * (SA * SA_inv) := by simp [Matrix.mul_assoc]
      _ = B_inv := by rw [hSA_cancel, hSA_cancel', Matrix.one_mul, Matrix.mul_one]
  have hRHS : SA_inv * SA_inv = psdRpow A hA.posSemidef (-1) := by
    dsimp only [SA_inv]; rw [hA_mul]; norm_num
  rwa [hLHS, hRHS] at hconj

/-! ### Petz Moment `P_Z(t) = Re Tr(A^t B^{1-t})`, Ando-Lieb Joint Concavity, and Petz DPI -/

/-- The Petz quasi-relative-entropy moment `P_{(A, B)}(t) = Re Tr(A^t B^{1-t})`, defined without
proof arguments via `matRpow`. -/
def petzMoment {idx : Type*} [Fintype idx] [DecidableEq idx]
    (A B : Matrix idx idx ℂ) (t : ℝ) : ℝ :=
  (matRpow A t * matRpow B (1 - t)).trace.re

lemma petzMoment_eq_psdRpow {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (t : ℝ) :
    petzMoment A B t = (psdRpow A hA t * psdRpow B hB (1 - t)).trace.re := by
  unfold petzMoment
  rw [matRpow_eq_psdRpow hA t, matRpow_eq_psdRpow hB (1 - t)]

lemma petzMoment_nonneg {idx : Type*} [Fintype idx] [DecidableEq idx]
    (A B : Matrix idx idx ℂ) (t : ℝ) :
    0 ≤ petzMoment A B t := by
  unfold petzMoment
  let SA := CFC.sqrt (matRpow A t)
  have hSA_psd : SA.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (matRpow A t))
  have hSA_herm : SA.IsHermitian := hSA_psd.isHermitian
  have hSAA : SA * SA = matRpow A t :=
    CFC.sqrt_mul_sqrt_self (matRpow A t) (matRpow_posSemidef A t).nonneg
  have hcyc : (matRpow A t * matRpow B (1 - t)).trace =
      (SA * matRpow B (1 - t) * SAᴴ).trace := by
    rw [hSA_herm.eq, ← hSAA, Matrix.mul_assoc SA SA, Matrix.trace_mul_comm SA, Matrix.mul_assoc]
  rw [hcyc]
  exact posSemidef_trace_re_nonneg ((matRpow_posSemidef B (1 - t)).mul_mul_conjTranspose_same SA)

lemma petzMoment_mono {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A₁ A₂ B₁ B₂ : Matrix idx idx ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hA : LoewnerLE A₁ A₂) (hB : LoewnerLE B₁ B₂)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    petzMoment A₁ B₁ t ≤ petzMoment A₂ B₂ t := by
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hAt := psdRpow_mono_of_loewnerLE hA₁ hA₂ hA ht
  have hBt := psdRpow_mono_of_loewnerLE hB₁ hB₂ hB ht'
  rw [petzMoment_eq_psdRpow hA₁ hB₁ t, petzMoment_eq_psdRpow hA₂ hB₂ t]
  let SA₁ := CFC.sqrt (psdRpow A₁ hA₁ t)
  have hSA₁_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (psdRpow A₁ hA₁ t))).isHermitian
  have hSA₁_sq : SA₁ * SA₁ = psdRpow A₁ hA₁ t :=
    CFC.sqrt_mul_sqrt_self (psdRpow A₁ hA₁ t) (psdRpow_posSemidef A₁ hA₁ t).nonneg
  have hstep1 : (psdRpow A₁ hA₁ t * psdRpow B₁ hB₁ (1 - t)).trace.re ≤
      (psdRpow A₁ hA₁ t * psdRpow B₂ hB₂ (1 - t)).trace.re := by
    have hle := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hBt SA₁)
    have hcyc : ∀ X : Matrix idx idx ℂ, (SA₁ * X * SA₁ᴴ).trace = (psdRpow A₁ hA₁ t * X).trace := by
      intro X; rw [hSA₁_herm.eq, Matrix.trace_mul_cycle SA₁ X SA₁, hSA₁_sq]
    rwa [hcyc, hcyc] at hle
  let SB₂ := CFC.sqrt (psdRpow B₂ hB₂ (1 - t))
  have hSB₂_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (psdRpow B₂ hB₂ (1 - t)))).isHermitian
  have hSB₂_sq : SB₂ * SB₂ = psdRpow B₂ hB₂ (1 - t) :=
    CFC.sqrt_mul_sqrt_self (psdRpow B₂ hB₂ (1 - t)) (psdRpow_posSemidef B₂ hB₂ (1 - t)).nonneg
  have hstep2 : (psdRpow A₁ hA₁ t * psdRpow B₂ hB₂ (1 - t)).trace.re ≤
      (psdRpow A₂ hA₂ t * psdRpow B₂ hB₂ (1 - t)).trace.re := by
    have hle := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hAt SB₂)
    have hcyc : ∀ X : Matrix idx idx ℂ,
        (SB₂ * X * SB₂ᴴ).trace = (X * psdRpow B₂ hB₂ (1 - t)).trace := by
      intro X
      rw [hSB₂_herm.eq, Matrix.trace_mul_comm (SB₂ * X) SB₂, ← Matrix.mul_assoc, hSB₂_sq,
        Matrix.trace_mul_comm]
    rwa [hcyc, hcyc] at hle
  exact le_trans hstep1 hstep2

lemma petzMoment_smul {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    petzMoment ((c : ℂ) • A) ((c : ℂ) • B) t =
      c * petzMoment A B t := by
  have hrpow_smul : ∀ {M : Matrix idx idx ℂ} (hM : M.PosSemidef) (s : ℝ),
      psdRpow ((c : ℂ) • M) (hM.smul (by exact_mod_cast le_of_lt hc)) s =
        ((c ^ s : ℝ) : ℂ) • psdRpow M hM s := by
    intro M hM s
    let hH := hM.isHermitian
    have hU : (hH.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
      hH.eigenvectorUnitary.2
    have hspec : M = (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
        diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
      have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
    obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
    have hev_nn : ∀ i, 0 ≤ ev i := by rw [hev]; exact hM.eigenvalues_nonneg
    obtain ⟨U, hU_eq⟩ : ∃ U : Matrix idx idx ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
    rw [← hev, ← hU_eq] at hspec
    rw [← hU_eq] at hU
    have hspec_c : (c : ℂ) • M = U * diagonal (fun i => ((c * ev i : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [psdRpow_eq_of_unitary_diag _ hU _ hspec_c s,
        psdRpow_eq_of_unitary_diag hM hU ev hspec s,
        ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      by_cases hpos : 0 < ev i
      · have hcpos : 0 < c * ev i := mul_pos hc hpos
        simp only [hcpos, hpos, ↓reduceIte]
        norm_cast
        exact Real.mul_rpow (le_of_lt hc) (le_of_lt hpos)
      · have h0 : ev i = 0 := le_antisymm (not_lt.mp hpos) (hev_nn i)
        simp [h0]
    · simp [hij]
  rw [petzMoment_eq_psdRpow (hA.smul (by exact_mod_cast le_of_lt hc))
      (hB.smul (by exact_mod_cast le_of_lt hc)) t,
    petzMoment_eq_psdRpow hA hB t,
    hrpow_smul hA t, hrpow_smul hB (1 - t), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]
  have hc_pow : ((c ^ t : ℝ) : ℂ) * ((c ^ (1 - t) : ℝ) : ℂ) = (c : ℂ) := by
    norm_cast
    rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
  rw [hc_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Helper lemmas for Kronecker products used in Ando's commuting tensor proof. -/
private lemma kronecker_conjTranspose' {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

private lemma kronecker_mul_kronecker' {l₁ m₁ n₁ l₂ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype m₂]
    (A : Matrix l₁ m₁ ℂ) (B : Matrix l₂ m₂ ℂ)
    (C : Matrix m₁ n₁ ℂ) (D : Matrix m₂ n₂ ℂ) :
    Matrix.kroneckerMap (· * ·) A B * Matrix.kroneckerMap (· * ·) C D =
      Matrix.kroneckerMap (· * ·) (A * C) (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

private lemma kronecker_one_one' {n₁ n₂ : Type*} [DecidableEq n₁] [DecidableEq n₂] :
    Matrix.kroneckerMap (· * ·) (1 : Matrix n₁ n₁ ℂ) (1 : Matrix n₂ n₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h1, h2]

private lemma unitary_kronecker' {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {U₁ : Matrix idx₁ idx₁ ℂ} {U₂ : Matrix idx₂ idx₂ ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup idx₁ ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup idx₂ ℂ) :
    Matrix.kroneckerMap (· * ·) U₁ U₂ ∈ Matrix.unitaryGroup (idx₁ × idx₂) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (Matrix.kroneckerMap (· * ·) U₁ U₂)ᴴ * Matrix.kroneckerMap (· * ·) U₁ U₂ = 1
  have h1 : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₁
  have h2 : U₂ᴴ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₂
  rw [kronecker_conjTranspose', kronecker_mul_kronecker', h1, h2, kronecker_one_one']

/-- **Ando-Lieb Superadditivity (Joint Concavity) of `petzMoment`**:
For all `A₁, A₂, B₁, B₂ ≥ 0` and all `t ∈ (0, 1)`,
`petzMoment A₁ B₁ t + petzMoment A₂ B₂ t ≤ petzMoment (A₁ + A₂) (B₁ + B₂) t`. -/
theorem petzMoment_superadd {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A₁ A₂ B₁ B₂ : Matrix idx idx ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    petzMoment A₁ B₁ t + petzMoment A₂ B₂ t ≤
      petzMoment (A₁ + A₂) (B₁ + B₂) t := by
  let Ω : idx × idx → ℂ := fun p => if p.1 = p.2 then (1 : ℂ) else 0
  have hΩ_contract : ∀ (M N : Matrix idx idx ℂ),
      star Ω ⬝ᵥ (Matrix.kroneckerMap (· * ·) M Nᵀ *ᵥ Ω) = (M * N).trace := by
    intro M N
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Ω, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · have h1 : star (if i = i then (1 : ℂ) else 0) = 1 := by simp
      rw [h1, one_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    · intro a _ hai; simp [hai.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  -- Step 1: for any `A > 0, B > 0`, `dyadicMean m k (A ⊗ 1) (1 ⊗ Bᵀ) = A^{k/2^m} ⊗ (B^{1-k/2^m})ᵀ`:
  have h_posDef_comm : ∀ {A B : Matrix idx idx ℂ} (hA : A.PosDef) (hB : B.PosDef),
      (Matrix.kroneckerMap (· * ·) A (1 : Matrix idx idx ℂ)).PosDef ∧
      (Matrix.kroneckerMap (· * ·) (1 : Matrix idx idx ℂ) Bᵀ).PosDef ∧
      ∀ (m k : ℕ), k ≤ 2 ^ m →
        dyadicMean m k (Matrix.kroneckerMap (· * ·) A (1 : Matrix idx idx ℂ))
            (Matrix.kroneckerMap (· * ·) (1 : Matrix idx idx ℂ) Bᵀ) =
          Matrix.kroneckerMap (· * ·)
            (psdRpow A hA.posSemidef ((k : ℝ) / (2 : ℝ) ^ m))
            (psdRpow B hB.posSemidef (1 - (k : ℝ) / (2 : ℝ) ^ m))ᵀ := by
    intro A B hA hB
    have hBT_pd : Bᵀ.PosDef := by
      have hBT_herm : Bᵀ.IsHermitian := by
        ext i j; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
        simpa only [Matrix.conjTranspose_apply] using
          congr_fun (congr_fun hB.posSemidef.isHermitian.eq j) i
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hBT_herm, fun x hx => ?_⟩
      have hsx_ne : star x ≠ 0 := star_ne_zero.mpr hx
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hsx_ne
      have hEq : star x ⬝ᵥ (Bᵀ *ᵥ x) = star (star x) ⬝ᵥ (B *ᵥ star x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hEq]; exact hpos
    let hHA := hA.posSemidef.isHermitian
    let hHBT := hBT_pd.posSemidef.isHermitian
    have hUA_mem : (hHA.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
      hHA.eigenvectorUnitary.2
    have hUB_mem : (hHBT.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
      hHBT.eigenvectorUnitary.2
    have hA_spec : A = (hHA.eigenvectorUnitary : Matrix idx idx ℂ) *
        diagonal (fun i => ((hHA.eigenvalues i : ℝ) : ℂ)) *
        (hHA.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
      have h := hHA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
    have hBT_spec : Bᵀ = (hHBT.eigenvectorUnitary : Matrix idx idx ℂ) *
        diagonal (fun j => ((hHBT.eigenvalues j : ℝ) : ℂ)) *
        (hHBT.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
      have h := hHBT.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
    obtain ⟨evA, hevA⟩ : ∃ evA : idx → ℝ, evA = hHA.eigenvalues := ⟨_, rfl⟩
    obtain ⟨evB, hevB⟩ : ∃ evB : idx → ℝ, evB = hHBT.eigenvalues := ⟨_, rfl⟩
    have hevA_pos : ∀ i, 0 < evA i := by intro i; rw [hevA]; exact posDef_eigenvalues_pos hA i
    have hevB_pos : ∀ j, 0 < evB j := by intro j; rw [hevB]; exact posDef_eigenvalues_pos hBT_pd j
    obtain ⟨UA, hUA_eq⟩ : ∃ UA : Matrix idx idx ℂ, UA = hHA.eigenvectorUnitary := ⟨_, rfl⟩
    obtain ⟨UB, hUB_eq⟩ : ∃ UB : Matrix idx idx ℂ, UB = hHBT.eigenvectorUnitary := ⟨_, rfl⟩
    rw [← hevA, ← hUA_eq] at hA_spec; rw [← hUA_eq] at hUA_mem
    rw [← hevB, ← hUB_eq] at hBT_spec; rw [← hUB_eq] at hUB_mem
    have hUA_mul' : UA * UAᴴ = 1 := Unitary.mul_star_self_of_mem hUA_mem
    have hUB_mul' : UB * UBᴴ = 1 := Unitary.mul_star_self_of_mem hUB_mem
    let U := Matrix.kroneckerMap (· * ·) UA UB
    have hU_mem : U ∈ Matrix.unitaryGroup (idx × idx) ℂ := unitary_kronecker' hUA_mem hUB_mem
    have hU_mul : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU_mem
    have hU_mul' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU_mem
    have hLA_spec : Matrix.kroneckerMap (· * ·) A (1 : Matrix idx idx ℂ) =
        U * diagonal (fun p : idx × idx => (evA p.1 : ℂ)) * Uᴴ := by
      have h1 : (1 : Matrix idx idx ℂ) = UB * diagonal (fun _ => (1 : ℂ)) * UBᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUB_mul']
      have hdiag : Matrix.kroneckerMap (· * ·)
          (diagonal (fun i => (evA i : ℂ))) (diagonal (fun _ : idx => (1 : ℂ))) =
          diagonal (fun p : idx × idx => (evA p.1 : ℂ)) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        by_cases h : (i₁, j₁) = (i₂, j₂)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [Matrix.kroneckerMap_apply]
        · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply]
          by_cases hi : i₁ = i₂
          · subst hi; have hj : j₁ ≠ j₂ := fun hj => h (Prod.ext rfl hj); simp [hj]
          · simp [hi]
      dsimp only [U]
      rw [← hdiag, kronecker_conjTranspose', kronecker_mul_kronecker', kronecker_mul_kronecker',
        ← hA_spec, ← h1]
    have hRB_spec : Matrix.kroneckerMap (· * ·) (1 : Matrix idx idx ℂ) Bᵀ =
        U * diagonal (fun p : idx × idx => (evB p.2 : ℂ)) * Uᴴ := by
      have h1 : (1 : Matrix idx idx ℂ) = UA * diagonal (fun _ => (1 : ℂ)) * UAᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUA_mul']
      have hdiag : Matrix.kroneckerMap (· * ·)
          (diagonal (fun _ : idx => (1 : ℂ))) (diagonal (fun j => (evB j : ℂ))) =
          diagonal (fun p : idx × idx => (evB p.2 : ℂ)) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        by_cases h : (i₁, j₁) = (i₂, j₂)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [Matrix.kroneckerMap_apply]
        · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply]
          by_cases hi : i₁ = i₂
          · subst hi; have hj : j₁ ≠ j₂ := fun hj => h (Prod.ext rfl hj); simp [hj]
          · simp [hi]
      dsimp only [U]
      rw [← hdiag, kronecker_conjTranspose', kronecker_mul_kronecker', kronecker_mul_kronecker',
        ← h1, ← hBT_spec]
    have hdiag_posDef : ∀ (d : idx × idx → ℝ), (∀ p, 0 < d p) →
        (U * diagonal (fun p => (d p : ℂ)) * Uᴴ).PosDef := by
      intro d hd
      have hpsd : (U * diagonal (fun p => (d p : ℂ)) * Uᴴ).PosSemidef := by
        refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
        rw [Matrix.posSemidef_diagonal_iff]; intro p; exact_mod_cast le_of_lt (hd p)
      rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hpsd]
      have hinv : (U * diagonal (fun p => (((d p)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
          (U * diagonal (fun p => (d p : ℂ)) * Uᴴ) = 1 := by
        have hassoc : (U * diagonal (fun p => (((d p)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
            (U * diagonal (fun p => (d p : ℂ)) * Uᴴ) =
            U * (diagonal (fun p => (((d p)⁻¹ : ℝ) : ℂ)) * diagonal (fun p => (d p : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU_mul, Matrix.one_mul]
        rw [hassoc, Matrix.diagonal_mul_diagonal]
        have hd1 : diagonal (fun p => (((d p)⁻¹ : ℝ) : ℂ) * (d p : ℂ)) = 1 := by
          rw [← Matrix.diagonal_one]; refine Matrix.diagonal_eq_diagonal_iff.mpr fun p => ?_
          norm_cast; exact inv_mul_cancel₀ (hd p).ne'
        rw [hd1, Matrix.mul_one, hU_mul']
      intro u v huv
      have h := congr_arg (U * diagonal (fun p => (((d p)⁻¹ : ℝ) : ℂ)) * Uᴴ).mulVec huv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
        Matrix.one_mulVec] at h
      exact h
    have hLA_pd : (Matrix.kroneckerMap (· * ·) A (1 : Matrix idx idx ℂ)).PosDef := by
      rw [hLA_spec]; exact hdiag_posDef _ fun p => hevA_pos p.1
    have hRB_pd : (Matrix.kroneckerMap (· * ·) (1 : Matrix idx idx ℂ) Bᵀ).PosDef := by
      rw [hRB_spec]; exact hdiag_posDef _ fun p => hevB_pos p.2
    -- Also show `(psdRpow B _ s)ᵀ = psdRpow Bᵀ _ s`!
    have hrpow_BT : ∀ s : ℝ, (psdRpow B hB.posSemidef s)ᵀ = psdRpow Bᵀ hBT_pd.posSemidef s := by
      intro s
      -- Spectral decomposition of `B` from `Bᵀ = UB * diag(evB) * UBᴴ`:
      -- `(Mᵀ)ᵀ = M` and `(X * Y)ᵀ = Yᵀ * Xᵀ`, `(UBᴴ)ᵀ = star UB`!
      let VB : Matrix idx idx ℂ := (UBᴴ)ᵀ
      have hVB_H : VBᴴ = UBᵀ := by
        ext i j; simp [VB, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      have hUB_mul : UBᴴ * UB = 1 := Unitary.star_mul_self_of_mem hUB_mem
      have hVB_mem : VB ∈ Matrix.unitaryGroup idx ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        change VBᴴ * VB = 1
        dsimp only [VB]; rw [hVB_H, ← Matrix.transpose_mul, hUB_mul, Matrix.transpose_one]
      have hB_spec : B = VB * diagonal (fun j => (evB j : ℂ)) * VBᴴ := by
        have h1 := congr_arg Matrix.transpose hBT_spec
        rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.diagonal_transpose] at h1
        rw [h1, hVB_H]; simp [VB, Matrix.mul_assoc]
      rw [psdRpow_eq_of_unitary_diag hB.posSemidef hVB_mem evB hB_spec s,
          psdRpow_eq_of_unitary_diag hBT_pd.posSemidef hUB_mem evB hBT_spec s]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hVB_H,
        Matrix.transpose_transpose, Matrix.mul_assoc]
      dsimp only [VB]; rw [Matrix.transpose_transpose]
    refine ⟨hLA_pd, hRB_pd, fun m k hk => ?_⟩
    rw [hLA_spec, hRB_spec,
      dyadicMean_commuting_unitary_diag hU_mem
        (fun p : idx × idx => hevA_pos p.1) (fun p : idx × idx => hevB_pos p.2) m k hk,
      hrpow_BT,
      psdRpow_eq_of_unitary_diag hA.posSemidef hUA_mem evA hA_spec _,
      psdRpow_eq_of_unitary_diag hBT_pd.posSemidef hUB_mem evB hBT_spec _]
    dsimp only [U]
    rw [kronecker_conjTranspose', ← kronecker_mul_kronecker', ← kronecker_mul_kronecker']
    congr 2
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases h : (i₁, j₁) = (i₂, j₂)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [Matrix.kroneckerMap_apply, hevA_pos i₁, hevB_pos j₁]
    · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply]
      by_cases hi : i₁ = i₂
      · subst hi; have hj : j₁ ≠ j₂ := fun hj => h (Prod.ext rfl hj); simp [hj]
      · simp [hi]
  have h_posDef_super : ∀ {X₁ X₂ Y₁ Y₂ : Matrix idx idx ℂ}
      (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef),
      petzMoment X₁ Y₁ t + petzMoment X₂ Y₂ t ≤
      petzMoment (X₁ + X₂) (Y₁ + Y₂) t := by
    intro X₁ X₂ Y₁ Y₂ hX₁ hX₂ hY₁ hY₂
    obtain ⟨hfl_le, hfl_tend⟩ := tendsto_dyadic_ratio ht
    let q : ℕ → ℝ := fun m => (Nat.floor (t * (2 : ℝ) ^ m) : ℝ) / (2 : ℝ) ^ m
    have h_each_m : ∀ m : ℕ,
        petzMoment X₁ Y₁ (q m) + petzMoment X₂ Y₂ (q m) ≤
        petzMoment (X₁ + X₂) (Y₁ + Y₂) (q m) := by
      intro m
      obtain ⟨hLX₁, hRY₁, hEq₁⟩ := h_posDef_comm hX₁ hY₁
      obtain ⟨hLX₂, hRY₂, hEq₂⟩ := h_posDef_comm hX₂ hY₂
      obtain ⟨_, _, hEqS⟩ := h_posDef_comm (hX₁.add hX₂) (hY₁.add hY₂)
      have hsup := dyadicMean_superadd hLX₁ hLX₂ hRY₁ hRY₂ m (Nat.floor (t * (2 : ℝ) ^ m))
      have hk_add_L : Matrix.kroneckerMap (· * ·) X₁ (1 : Matrix idx idx ℂ) +
          Matrix.kroneckerMap (· * ·) X₂ (1 : Matrix idx idx ℂ) =
          Matrix.kroneckerMap (· * ·) (X₁ + X₂) (1 : Matrix idx idx ℂ) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply, add_mul]
      have hk_add_R : Matrix.kroneckerMap (· * ·) (1 : Matrix idx idx ℂ) Y₁ᵀ +
          Matrix.kroneckerMap (· * ·) (1 : Matrix idx idx ℂ) Y₂ᵀ =
          Matrix.kroneckerMap (· * ·) (1 : Matrix idx idx ℂ) (Y₁ + Y₂)ᵀ := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      rw [hk_add_L, hk_add_R, hEq₁ m _ (hfl_le m), hEq₂ m _ (hfl_le m),
        hEqS m _ (hfl_le m)] at hsup
      have hq := hsup.re_dotProduct_nonneg Ω
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
        hΩ_contract, RCLike.re_to_complex, Complex.sub_re, Complex.add_re] at hq
      rw [petzMoment_eq_psdRpow hX₁.posSemidef hY₁.posSemidef (q m),
          petzMoment_eq_psdRpow hX₂.posSemidef hY₂.posSemidef (q m),
          petzMoment_eq_psdRpow (hX₁.add hX₂).posSemidef (hY₁.add hY₂).posSemidef (q m)]
      dsimp only [q]; linarith
    have h_petz_tend : ∀ {X Y : Matrix idx idx ℂ} (hX : X.PosDef) (hY : Y.PosDef),
        Filter.Tendsto (fun m : ℕ => petzMoment X Y (q m))
          Filter.atTop (nhds (petzMoment X Y t)) := by
      intro X Y hX hY
      have h_entry_tend : ∀ {M : Matrix idx idx ℂ} (hM : M.PosDef) (f : ℝ → ℝ)
          (hf : Filter.Tendsto (fun m => f (q m)) Filter.atTop (nhds (f t))) (i j : idx),
          Filter.Tendsto (fun m => psdRpow M hM.posSemidef (f (q m)) i j)
            Filter.atTop (nhds (psdRpow M hM.posSemidef (f t) i j)) := by
        intro M hM f hf i j
        let hH := hM.posSemidef.isHermitian
        have hU : (hH.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
          hH.eigenvectorUnitary.2
        have hspec : M = (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
            diagonal (fun r => ((hH.eigenvalues r : ℝ) : ℂ)) *
            (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
          have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
        obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
        have hev_pos : ∀ r, 0 < ev r := by intro r; rw [hev]; exact posDef_eigenvalues_pos hM r
        obtain ⟨U, hU_eq⟩ : ∃ U : Matrix idx idx ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
        rw [← hev, ← hU_eq] at hspec; rw [← hU_eq] at hU
        have hrpow_s : ∀ s : ℝ, psdRpow M hM.posSemidef s =
            U * diagonal (fun r => (((ev r) ^ s : ℝ) : ℂ)) * Uᴴ := by
          intro s; rw [psdRpow_eq_of_unitary_diag hM.posSemidef hU ev hspec s]
          congr 2; refine Matrix.diagonal_eq_diagonal_iff.mpr fun r => by simp [hev_pos r]
        simp_rw [hrpow_s, mul_diagonal_mul_conjTranspose_apply]
        refine tendsto_sum_finset _ fun r _ => ?_
        refine (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
        refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
        simp_rw [Real.rpow_def_of_pos (hev_pos r)]
        exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hf)
      simp_rw [petzMoment_eq_psdRpow hX.posSemidef hY.posSemidef]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine tendsto_sum_finset _ fun i _ => ?_
      refine tendsto_sum_finset _ fun j _ => ?_
      refine Complex.continuous_re.continuousAt.tendsto.comp ?_
      exact (h_entry_tend hX id hfl_tend i j).mul
        (h_entry_tend hY (fun s => 1 - s) (tendsto_const_nhds.sub hfl_tend) j i)
    exact le_of_tendsto_of_tendsto
      ((h_petz_tend hX₁ hY₁).add (h_petz_tend hX₂ hY₂))
      (h_petz_tend (hX₁.add hX₂) (hY₁.add hY₂))
      (Filter.Eventually.of_forall h_each_m)
  -- Step 3: pass `ε_k = 1 / (k + 1) → 0` for `PosSemidef`:
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have h_reg_each : ∀ k : ℕ,
      petzMoment (A₁ + (ε k : ℂ) • 1) (B₁ + (ε k : ℂ) • 1) t +
        petzMoment (A₂ + (ε k : ℂ) • 1) (B₂ + (ε k : ℂ) • 1) t ≤
      petzMoment ((A₁ + A₂) + ((2 * ε k : ℝ) : ℂ) • 1)
          ((B₁ + B₂) + ((2 * ε k : ℝ) : ℂ) • 1) t := by
    intro k
    have hsumA : (A₁ + (ε k : ℂ) • 1) + (A₂ + (ε k : ℂ) • 1) =
        (A₁ + A₂) + ((2 * ε k : ℝ) : ℂ) • 1 := by
      ext i j; simp; ring
    have hsumB : (B₁ + (ε k : ℂ) • 1) + (B₂ + (ε k : ℂ) • 1) =
        (B₁ + B₂) + ((2 * ε k : ℝ) : ℂ) • 1 := by
      ext i j; simp; ring
    have h := h_posDef_super
      (posDef_add_pos_smul_one hA₁ (hε_pos k))
      (posDef_add_pos_smul_one hA₂ (hε_pos k))
      (posDef_add_pos_smul_one hB₁ (hε_pos k))
      (posDef_add_pos_smul_one hB₂ (hε_pos k))
    rwa [hsumA, hsumB] at h
  have h_reg_petz_tend : ∀ {A B : Matrix idx idx ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
      {c : ℝ} (hc : 0 < c),
      Filter.Tendsto (fun k : ℕ =>
          petzMoment (A + ((c * ε k : ℝ) : ℂ) • 1) (B + ((c * ε k : ℝ) : ℂ) • 1) t)
        Filter.atTop (nhds (petzMoment A B t)) := by
    intro A B hA hB c hc
    have h_ent : ∀ {M : Matrix idx idx ℂ} (hM : M.PosSemidef) {s : ℝ} (hs : 0 < s) (i j : idx),
        Filter.Tendsto (fun k : ℕ =>
            psdRpow (M + ((c * ε k : ℝ) : ℂ) • 1)
              (posDef_add_pos_smul_one hM (mul_pos hc (hε_pos k))).posSemidef s i j)
          Filter.atTop (nhds (psdRpow M hM s i j)) := by
      intro M hM s hs i j
      let hH := hM.isHermitian
      have hU : (hH.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
        hH.eigenvectorUnitary.2
      have hUU' : (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
          (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ = 1 :=
        Unitary.mul_star_self_of_mem hU
      have hspec : M = (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
          diagonal (fun r => ((hH.eigenvalues r : ℝ) : ℂ)) *
          (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
        have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
      obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
      have hev_nn : ∀ r, 0 ≤ ev r := by rw [hev]; exact hM.eigenvalues_nonneg
      obtain ⟨U, hU_eq⟩ : ∃ U : Matrix idx idx ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
      rw [← hev, ← hU_eq] at hspec; rw [← hU_eq] at hU hUU'
      have hone : (1 : Matrix idx idx ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
      have hspec_k : ∀ k : ℕ, M + ((c * ε k : ℝ) : ℂ) • 1 =
          U * diagonal (fun r => ((ev r + c * ε k : ℝ) : ℂ)) * Uᴴ := by
        intro k; conv_lhs => rw [hspec, hone]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
      have hrpow_M := psdRpow_eq_of_unitary_diag hM hU ev hspec s
      have hrpow_k : ∀ k : ℕ,
          psdRpow (M + ((c * ε k : ℝ) : ℂ) • 1)
            (posDef_add_pos_smul_one hM (mul_pos hc (hε_pos k))).posSemidef s =
          U * diagonal (fun r => (((ev r + c * ε k) ^ s : ℝ) : ℂ)) * Uᴴ := by
        intro k; rw [psdRpow_eq_of_unitary_diag _ hU _ (hspec_k k) s]
        congr 2; refine Matrix.diagonal_eq_diagonal_iff.mpr fun r => ?_
        have hp : 0 < ev r + c * ε k := add_pos_of_nonneg_of_pos (hev_nn r) (mul_pos hc (hε_pos k))
        simp only [hp, ↓reduceIte]
      simp_rw [hrpow_k, hrpow_M, mul_diagonal_mul_conjTranspose_apply]
      refine tendsto_sum_finset _ fun r _ => ?_
      refine (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h_inv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 : Filter.Tendsto (fun k : ℕ => c * ε k) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul h_inv
      have h_add : Filter.Tendsto (fun k : ℕ => ev r + c * ε k) Filter.atTop (nhds (ev r)) := by
        simpa only [add_zero] using tendsto_const_nhds.add h0
      have h_rp := (Real.continuousAt_rpow_const (ev r) s (Or.inr (le_of_lt hs))).tendsto.comp h_add
      have hval : (if 0 < ev r then (ev r) ^ s else 0) = (ev r) ^ s := by
        by_cases hp : 0 < ev r
        · simp [hp]
        · have h0' : ev r = 0 := le_antisymm (not_lt.mp hp) (hev_nn r)
          simp [h0', Real.zero_rpow hs.ne']
      rwa [hval]
    have hEq_k : ∀ k : ℕ,
        petzMoment (A + ((c * ε k : ℝ) : ℂ) • 1) (B + ((c * ε k : ℝ) : ℂ) • 1) t =
        (psdRpow (A + ((c * ε k : ℝ) : ℂ) • 1)
          (posDef_add_pos_smul_one hA (mul_pos hc (hε_pos k))).posSemidef t *
         psdRpow (B + ((c * ε k : ℝ) : ℂ) • 1)
          (posDef_add_pos_smul_one hB (mul_pos hc (hε_pos k))).posSemidef (1 - t)).trace.re :=
      fun k => petzMoment_eq_psdRpow _ _ t
    simp_rw [hEq_k, petzMoment_eq_psdRpow hA hB t]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine tendsto_sum_finset _ fun i _ => ?_
    refine tendsto_sum_finset _ fun j _ => ?_
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    have ht' : 0 < 1 - t := sub_pos.mpr ht.2
    exact (h_ent hA ht.1 i j).mul (h_ent hB ht' j i)
  have hL1 : Filter.Tendsto
      (fun k : ℕ => petzMoment (A₁ + (ε k : ℂ) • 1) (B₁ + (ε k : ℂ) • 1) t)
      Filter.atTop (nhds (petzMoment A₁ B₁ t)) := by
    simpa only [one_mul] using h_reg_petz_tend hA₁ hB₁ zero_lt_one
  have hL2 : Filter.Tendsto
      (fun k : ℕ => petzMoment (A₂ + (ε k : ℂ) • 1) (B₂ + (ε k : ℂ) • 1) t)
      Filter.atTop (nhds (petzMoment A₂ B₂ t)) := by
    simpa only [one_mul] using h_reg_petz_tend hA₂ hB₂ zero_lt_one
  exact le_of_tendsto_of_tendsto (hL1.add hL2)
    (h_reg_petz_tend (hA₁.add hA₂) (hB₁.add hB₂) two_pos)
    (Filter.Eventually.of_forall h_reg_each)

/-- Finite-sum superadditivity of `petzMoment` over any finite index type `ι`. -/
lemma petzMoment_fintype_sum_ge {ι idx : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype idx] [DecidableEq idx]
    (A B : ι → Matrix idx idx ℂ)
    (hA : ∀ s : ι, (A s).PosSemidef) (hB : ∀ s : ι, (B s).PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ s : ι, petzMoment (A s) (B s) t ≤
      petzMoment (∑ s : ι, A s) (∑ s : ι, B s) t := by
  have h_finset : ∀ (S : Finset ι),
      ∑ s ∈ S, petzMoment (A s) (B s) t ≤
        petzMoment (∑ s ∈ S, A s) (∑ s ∈ S, B s) t := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact petzMoment_nonneg 0 0 t
    | @insert a S' ha ih =>
        simp only [Finset.sum_insert ha]
        exact le_trans (add_le_add (le_refl _) ih)
          (petzMoment_superadd (hA a) (Matrix.posSemidef_sum S' fun s _ => hA s)
            (hB a) (Matrix.posSemidef_sum S' fun s _ => hB s) ht)
  exact h_finset Finset.univ

/-- Isometric covariance of `psdRpow`: for any isometry `V : Matrix idx₂ idx₁ ℂ` (`Vᴴ * V = 1`),
any `M.PosSemidef`, and any exponent `s : ℝ`,
`psdRpow (V * M * Vᴴ) _ s = V * psdRpow M hM s * Vᴴ`. -/
lemma psdRpow_isometry_conj {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {V : Matrix idx₂ idx₁ ℂ} (hV : Vᴴ * V = 1)
    {M : Matrix idx₁ idx₁ ℂ} (hM : M.PosSemidef) (s : ℝ) :
    psdRpow (V * M * Vᴴ) (hM.mul_mul_conjTranspose_same V) s =
      V * psdRpow M hM s * Vᴴ := by
  let hH := hM.isHermitian
  have hU_mem : (hH.eigenvectorUnitary : Matrix idx₁ idx₁ ℂ) ∈ Matrix.unitaryGroup idx₁ ℂ :=
    hH.eigenvectorUnitary.2
  have hUU : (hH.eigenvectorUnitary : Matrix idx₁ idx₁ ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix idx₁ idx₁ ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hU_mem
  have hspec : M = (hH.eigenvectorUnitary : Matrix idx₁ idx₁ ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix idx₁ idx₁ ℂ)ᴴ := by
    have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
  obtain ⟨ev, hev⟩ : ∃ ev : idx₁ → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
  obtain ⟨U, hU_eq⟩ : ∃ U : Matrix idx₁ idx₁ ℂ, U = hH.eigenvectorUnitary := ⟨_, rfl⟩
  rw [← hev, ← hU_eq] at hspec; rw [← hU_eq] at hU_mem hUU
  let W₀ : Matrix idx₂ idx₁ ℂ := V * U
  have hW₀ : W₀ᴴ * W₀ = 1 := by
    dsimp only [W₀]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V U, hV,
      Matrix.one_mul, hUU]
  -- Extend orthonormal columns of `W₀` to a square unitary `W ∈ unitaryGroup idx₂ ℂ`:
  let toE := (WithLp.equiv 2 (idx₂ → ℂ)).symm
  let col₀ : idx₁ → EuclideanSpace ℂ idx₂ := fun i => toE (fun r => W₀ r i)
  have hcol₀_ortho : Orthonormal ℂ col₀ := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have h := congr_fun (congr_fun hW₀ i) j
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, col₀, toE]
      using h
  let S_sub : Submodule ℂ (EuclideanSpace ℂ idx₂) := Submodule.span ℂ (Set.range col₀)
  have hS_dim : Module.finrank ℂ S_sub = Fintype.card idx₁ :=
    finrank_span_eq_card hcol₀_ortho.linearIndependent
  have hcard_sum : Fintype.card (idx₁ ⊕ Fin (Module.finrank ℂ (S_subᗮ : Submodule ℂ (EuclideanSpace ℂ idx₂)))) =
      Fintype.card idx₂ := by
    rw [Fintype.card_sum, Fintype.card_fin, ← hS_dim]
    have h1 := S_sub.finrank_add_finrank_orthogonal
    have h2 : Module.finrank ℂ (EuclideanSpace ℂ idx₂) = Fintype.card idx₂ := finrank_euclideanSpace
    omega
  let eIdx : (idx₁ ⊕ Fin (Module.finrank ℂ (S_subᗮ : Submodule ℂ (EuclideanSpace ℂ idx₂)))) ≃ idx₂ :=
    Fintype.equivOfCardEq hcard_sum
  let bPerp := stdOrthonormalBasis ℂ (S_subᗮ : Submodule ℂ (EuclideanSpace ℂ idx₂))
  let colSum : (idx₁ ⊕ Fin (Module.finrank ℂ (S_subᗮ : Submodule ℂ (EuclideanSpace ℂ idx₂)))) →
      EuclideanSpace ℂ idx₂ :=
    Sum.elim col₀ (fun k => (bPerp k).1)
  have hcolSum_ortho : Orthonormal ℂ colSum := by
    rw [orthonormal_iff_ite]
    rintro (i | k₁) (j | k₂)
    · simpa [colSum] using orthonormal_iff_ite.mp hcol₀_ortho i j
    · simp only [colSum, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self i)) (bPerp k₂).2
    · simp only [colSum, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      rw [← inner_conj_symm, Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self j)) (bPerp k₁).2, map_zero]
    · have h := orthonormal_iff_ite.mp bPerp.orthonormal k₁ k₂
      simpa [colSum] using h
  let W : Matrix idx₂ idx₂ ℂ := Matrix.of fun r c => (colSum (eIdx.symm c)).ofLp r
  have hW_mem : W ∈ Matrix.unitaryGroup idx₂ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Wᴴ * W = 1
    ext c₁ c₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, W, Matrix.of_apply]
    have h := orthonormal_iff_ite.mp hcolSum_ortho (eIdx.symm c₁) (eIdx.symm c₂)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h.trans (by by_cases hc : c₁ = c₂ <;> simp [hc])
  let dExt : idx₂ → ℝ := fun c => Sum.elim ev (fun _ => (0 : ℝ)) (eIdx.symm c)
  have hConj_eq : ∀ (f : idx₁ → ℝ),
      W * diagonal (fun c => ((Sum.elim f (fun _ => (0 : ℝ)) (eIdx.symm c) : ℝ) : ℂ)) * Wᴴ =
      W₀ * diagonal (fun i => (f i : ℂ)) * W₀ᴴ := by
    intro f
    ext r₁ r₂
    rw [mul_diagonal_mul_conjTranspose_apply, mul_diagonal_mul_conjTranspose_apply]
    simp only [W, Matrix.of_apply]
    rw [← eIdx.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Complex.ofReal_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  have hVMV_spec : V * M * Vᴴ = W * diagonal (fun c => (dExt c : ℂ)) * Wᴴ := by
    dsimp only [dExt]
    rw [hConj_eq ev]
    dsimp only [W₀]
    calc V * M * Vᴴ = V * (U * diagonal (fun i => (ev i : ℂ)) * Uᴴ) * Vᴴ := by rw [← hspec]
      _ = (V * U) * diagonal (fun i => (ev i : ℂ)) * (V * U)ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [psdRpow_eq_of_unitary_diag _ hW_mem dExt hVMV_spec s,
      psdRpow_eq_of_unitary_diag hM hU_mem ev hspec s]
  have h_ite_sum : (fun c : idx₂ => ((if 0 < dExt c then (dExt c) ^ s else 0 : ℝ) : ℂ)) =
      (fun c : idx₂ => ((Sum.elim (fun i => if 0 < ev i then (ev i) ^ s else 0)
        (fun _ => (0 : ℝ)) (eIdx.symm c) : ℝ) : ℂ)) := by
    funext c
    rcases h : eIdx.symm c with i | k <;> simp [dExt, h]
  rw [h_ite_sum, hConj_eq]
  dsimp only [W₀]
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma petzMoment_isometry_conj {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {V : Matrix idx₂ idx₁ ℂ} (hV : Vᴴ * V = 1)
    {A B : Matrix idx₁ idx₁ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (t : ℝ) :
    petzMoment (V * A * Vᴴ) (V * B * Vᴴ) t =
      petzMoment A B t := by
  rw [petzMoment_eq_psdRpow (hA.mul_mul_conjTranspose_same V) (hB.mul_mul_conjTranspose_same V) t,
      petzMoment_eq_psdRpow hA hB t,
      psdRpow_isometry_conj hV hA t, psdRpow_isometry_conj hV hB (1 - t)]
  have htr : ((V * psdRpow A hA t * Vᴴ) * (V * psdRpow B hB (1 - t) * Vᴴ)).trace =
      (psdRpow A hA t * psdRpow B hB (1 - t)).trace := by
    calc ((V * psdRpow A hA t * Vᴴ) * (V * psdRpow B hB (1 - t) * Vᴴ)).trace
        = (V * psdRpow A hA t * (Vᴴ * V) * psdRpow B hB (1 - t) * Vᴴ).trace := by
          simp [Matrix.mul_assoc]
      _ = (V * (psdRpow A hA t * psdRpow B hB (1 - t)) * Vᴴ).trace := by
          rw [hV, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = ((Vᴴ * V) * (psdRpow A hA t * psdRpow B hB (1 - t))).trace := by
          rw [Matrix.trace_mul_cycle V _ Vᴴ, Matrix.mul_assoc]
      _ = (psdRpow A hA t * psdRpow B hB (1 - t)).trace := by rw [hV, Matrix.one_mul]
  rw [htr]

/-- Discrete root-of-unity orthogonality on `Fin d` (`d ≥ 1`):
`∑ b : Fin d, exp(2πi b (j - k) / d) = if j = k then d else 0`. -/
private lemma sum_roots_of_unity_fin {d : ℕ} (hd : 1 ≤ d) (j k : Fin d) :
    (∑ b : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * ((b.1 : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ))) / (d : ℝ))) =
      if j = k then (d : ℂ) else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  by_cases hjk : j = k
  · subst hjk
    simp [Finset.sum_const]
  · simp only [hjk, ↓reduceIte]
    let θ : ℝ := 2 * Real.pi * ((j.1 : ℝ) - (k.1 : ℝ)) / (d : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hpow : ∀ b : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ))) / (d : ℝ)) =
          ζ ^ b := by
      intro b
      dsimp only [ζ, θ]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hsum_range : (∑ b : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * ((b.1 : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ))) / (d : ℝ))) =
        ∑ b ∈ Finset.range d, ζ ^ b := by
      rw [Fin.sum_univ_eq_sum_range (fun b : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ))) / (d : ℝ)))]
      exact Finset.sum_congr rfl fun b _ => hpow b
    rw [hsum_range]
    have hζ_d : ζ ^ d = 1 := by
      rw [← hpow d]
      have harg : 2 * Real.pi * Complex.I * ((d : ℝ) * ((j.1 : ℝ) - (k.1 : ℝ))) / (d : ℝ) =
          (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hd_c : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        push_cast
        field_simp [hd_c]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((j.1 : ℤ) - (k.1 : ℤ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1
      have hexp := Complex.exp_eq_one_iff.mp h1
      rcases hexp with ⟨m, hm⟩
      -- Take imaginary parts of `↑θ * I = ↑m * (2 * π * I)`:
      have him := congr_arg Complex.im hm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, Complex.intCast_im, Complex.intCast_re] at him
      -- Wait: compute `im` cleanly via multiplying by `-I` or checking `re` after cancelling `2πI`:
      have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((θ : ℂ) * Complex.I) / (2 * (Real.pi : ℂ) * Complex.I) = (m : ℂ) := by
        rw [hm]; exact mul_div_cancel_right₀ (m : ℂ) h2piI_ne
      have hLHS : ((θ : ℂ) * Complex.I) / (2 * (Real.pi : ℂ) * Complex.I) =
          ((((j.1 : ℝ) - (k.1 : ℝ)) / (d : ℝ) : ℝ) : ℂ) := by
        dsimp only [θ]
        have hpi_c : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have hd_c : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        push_cast
        field_simp [hpi_c, hd_c, Complex.I_ne_zero]
      rw [hLHS] at hdiv
      have hreal : ((j.1 : ℝ) - (k.1 : ℝ)) / (d : ℝ) = (m : ℝ) := by exact_mod_cast hdiv
      have hprod_eq : (j.1 : ℝ) - (k.1 : ℝ) = (m : ℝ) * (d : ℝ) := by
        exact (div_eq_iff hd_pos.ne').mp hreal
      have hint_eq : (j.1 : ℤ) - (k.1 : ℤ) = m * (d : ℤ) := by exact_mod_cast hprod_eq
      have hj_lt : (j.1 : ℤ) < (d : ℤ) := by exact_mod_cast j.2
      have hk_lt : (k.1 : ℤ) < (d : ℤ) := by exact_mod_cast k.2
      have hjk_val : (j.1 : ℤ) ≠ (k.1 : ℤ) := by
        intro h; exact hjk (Fin.ext (by exact_mod_cast h))
      -- `-(d : ℤ) < j - k < d` and `j - k = m * d` implies `m = 0`, contradicting `j ≠ k`!
      have hm0 : m = 0 := by nlinarith
      rw [hm0, zero_mul] at hint_eq
      exact hjk_val (sub_eq_zero.mp hint_eq)
    have hgeom := geom_sum_mul ζ d
    rw [hζ_d, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- **Petz Data Processing Inequality (`petzMoment_le_cptp`)**:
For every `CPTPMap` `Φ : CPTPMap idx₁ idx₂`, all positive semidefinite matrices
`A, B : Matrix idx₁ idx₁ ℂ`, and every `t ∈ (0, 1)`,
`petzMoment A B t ≤ petzMoment (Φ.apply A) (Φ.apply B) t`. -/
theorem petzMoment_le_cptp {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (Φ : CPTPMap idx₁ idx₂)
    {A B : Matrix idx₁ idx₁ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    petzMoment A B t ≤ petzMoment (Φ.apply A) (Φ.apply B) t := by
  by_cases hempty : IsEmpty idx₁
  · have : IsEmpty idx₁ := hempty
    have hA0 : A = 0 := Matrix.ext fun i => hempty.elim i
    have hB0 : B = 0 := Matrix.ext fun i => hempty.elim i
    subst hA0; subst hB0
    have h0 : petzMoment (0 : Matrix idx₁ idx₁ ℂ) 0 t = 0 := by
      unfold petzMoment; simp [Matrix.trace]
    rw [h0]
    exact petzMoment_nonneg _ _ t
  · have hne1 : Nonempty idx₁ := not_isEmpty_iff.mp hempty
    let d := Φ.krausLen
    have hd_ge1 : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have htp := Φ.trace_preserving
      have hsum0 : (∑ r : Fin Φ.krausLen, (Φ.kraus r)ᴴ * Φ.kraus r) = 0 := by
        refine Finset.sum_eq_zero fun r _ => False.elim (by have := r.2; dsimp [d] at hd0; omega)
      rw [hsum0] at htp
      let i₀ : idx₁ := Classical.arbitrary idx₁
      have h10 := congr_fun (congr_fun htp i₀) i₀
      simp at h10
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd_ge1)
    -- Stinespring isometry `V : Matrix (idx₂ × Fin d) idx₁ ℂ`:
    let V : Matrix (idx₂ × Fin d) idx₁ ℂ := Matrix.of fun p i => Φ.kraus p.2 p.1 i
    have hV : Vᴴ * V = 1 := by
      rw [← Φ.trace_preserving]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.sum_apply]
      rw [Finset.sum_comm]
    -- Discrete Weyl unitaries on `Fin d`: shift `a : Fin d` and phase `b : Fin d`:
    let shiftPerm : Fin d → Equiv.Perm (Fin d) := fun a =>
      { toFun := fun j => ⟨(j.1 + a.1) % d, Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one hd_ge1)⟩
        invFun := fun j => ⟨(j.1 + (d - a.1 % d)) % d,
          Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one hd_ge1)⟩
        left_inv := fun j => by
          ext; dsimp only
          have ha_lt : a.1 < d := a.2
          rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_add_mod,
            Nat.add_assoc j.1 a.1 (d - a.1), Nat.add_sub_of_le (le_of_lt ha_lt),
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        right_inv := fun j => by
          ext; dsimp only
          have ha_lt : a.1 < d := a.2
          rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_add_mod,
            Nat.add_assoc j.1 (d - a.1) a.1, Nat.sub_add_cancel (le_of_lt ha_lt),
            Nat.add_mod_right, Nat.mod_eq_of_lt j.2] }
    let weylU : Fin d × Fin d → Matrix (idx₂ × Fin d) (idx₂ × Fin d) ℂ := fun ab =>
      Matrix.kroneckerMap (· * ·) (1 : Matrix idx₂ idx₂ ℂ)
        (Matrix.of fun r s : Fin d =>
          if r = shiftPerm ab.1 s then
            Complex.exp (2 * Real.pi * Complex.I * (((ab.2.1 * s.1 : ℕ) : ℝ)) / (d : ℝ))
          else 0)
    have hweyl_unit : ∀ ab : Fin d × Fin d, (weylU ab)ᴴ * weylU ab = 1 := by
      intro ⟨a, b⟩
      dsimp only [weylU]
      rw [kronecker_conjTranspose', kronecker_mul_kronecker', Matrix.conjTranspose_one,
        Matrix.one_mul]
      suffices h2 : (Matrix.of fun r s : Fin d =>
          if r = shiftPerm a s then
            Complex.exp (2 * Real.pi * Complex.I * (((b.1 * s.1 : ℕ) : ℝ)) / (d : ℝ))
          else 0)ᴴ *
          (Matrix.of fun r s : Fin d =>
          if r = shiftPerm a s then
            Complex.exp (2 * Real.pi * Complex.I * (((b.1 * s.1 : ℕ) : ℝ)) / (d : ℝ))
          else 0) = 1 by
        rw [h2, kronecker_one_one']
      ext s₁ s₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (shiftPerm a s₁)]
      · simp only [↓reduceIte]
        by_cases hs : s₁ = s₂
        · subst hs
          simp only [↓reduceIte]
          -- `star (exp (i θ)) * exp (i θ) = 1` since `θ` is real:
          let θ : ℝ := 2 * Real.pi * ((b.1 * s₁.1 : ℕ) : ℝ) / (d : ℝ)
          have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (((b.1 * s₁.1 : ℕ) : ℝ)) / (d : ℝ)) =
              Complex.exp ((θ : ℂ) * Complex.I) := by
            dsimp only [θ]; congr 1; push_cast; ring
          rw [hexp_eq, RCLike.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add,
            neg_add_cancel, Complex.exp_zero]
        · have hperm_ne : shiftPerm a s₁ ≠ shiftPerm a s₂ :=
            fun h => hs ((shiftPerm a).injective h)
          simp [hs, hperm_ne]
      · intro r _ hr
        simp [hr]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    -- Show `∑ ab : Fin d × Fin d, (weylU ab * V) * X * (weylU ab * V)ᴴ = (d : ℂ) • (Φ.apply X ⊗ 1)`:
    have htwirl : ∀ X : Matrix idx₁ idx₁ ℂ,
        (∑ ab : Fin d × Fin d, (weylU ab * V) * X * (weylU ab * V)ᴴ) =
        ((d : ℝ) : ℂ) • Matrix.kroneckerMap (· * ·) (Φ.apply X) (1 : Matrix (Fin d) (Fin d) ℂ) := by
      intro X
      let M := V * X * Vᴴ
      have hM_tr : ∀ x y : idx₂, ∑ s : Fin d, M (x, s) (y, s) = Φ.apply X x y := by
        intro x y
        dsimp only [M, V]
        simp only [CPTPMap.apply, CPMap.apply, Matrix.sum_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply]
        rfl
      ext ⟨x, r₁⟩ ⟨y, r₂⟩
      have hterm : ∀ ab : Fin d × Fin d,
          ((weylU ab * V) * X * (weylU ab * V)ᴴ) (x, r₁) (y, r₂) =
          (weylU ab * M * (weylU ab)ᴴ) (x, r₁) (y, r₂) := by
        intro ab; dsimp only [M]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp only [Matrix.sum_apply, hterm, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      -- Evaluate `(weylU (a, b) * M * (weylU (a, b))ᴴ) (x, r₁) (y, r₂)`:
      have h_entry : ∀ a b : Fin d,
          (weylU (a, b) * M * (weylU (a, b))ᴴ) (x, r₁) (y, r₂) =
          M (x, (shiftPerm a).symm r₁) (y, (shiftPerm a).symm r₂) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((b.1 : ℝ) * ((((shiftPerm a).symm r₁).1 : ℝ) - (((shiftPerm a).symm r₂).1 : ℝ))) /
              (d : ℝ)) := by
        intro a b
        simp only [weylU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single y]
        · rw [Finset.sum_eq_single ((shiftPerm a).symm r₂)]
          · rw [Finset.sum_eq_single x]
            · rw [Finset.sum_eq_single ((shiftPerm a).symm r₁)]
              · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
                let s₁ := (shiftPerm a).symm r₁
                let s₂ := (shiftPerm a).symm r₂
                let θ₁ : ℝ := 2 * Real.pi * ((b.1 * s₁.1 : ℕ) : ℝ) / (d : ℝ)
                let θ₂ : ℝ := 2 * Real.pi * ((b.1 * s₂.1 : ℕ) : ℝ) / (d : ℝ)
                have he1 : Complex.exp (2 * Real.pi * Complex.I * (((b.1 * s₁.1 : ℕ) : ℝ)) / (d : ℝ)) =
                    Complex.exp ((θ₁ : ℂ) * Complex.I) := by dsimp [θ₁]; congr 1; push_cast; ring
                have he2 : Complex.exp (2 * Real.pi * Complex.I * (((b.1 * s₂.1 : ℕ) : ℝ)) / (d : ℝ)) =
                    Complex.exp ((θ₂ : ℂ) * Complex.I) := by dsimp [θ₂]; congr 1; push_cast; ring
                rw [he1, he2, RCLike.star_def, ← Complex.exp_conj]
                simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
                calc Complex.exp ((θ₁ : ℂ) * Complex.I) * M (x, s₁) (y, s₂) *
                      Complex.exp (-((θ₂ : ℂ) * Complex.I))
                    = M (x, s₁) (y, s₂) *
                        (Complex.exp ((θ₁ : ℂ) * Complex.I) *
                          Complex.exp (-((θ₂ : ℂ) * Complex.I))) := by ring
                  _ = M (x, s₁) (y, s₂) *
                        Complex.exp (2 * Real.pi * Complex.I *
                          ((b.1 : ℝ) * ((s₁.1 : ℝ) - (s₂.1 : ℝ))) / (d : ℝ)) := by
                        rw [← Complex.exp_add]
                        congr 2; dsimp only [θ₁, θ₂]; push_cast; ring
              · intro s _ hs
                have hr : r₁ ≠ shiftPerm a s := fun h => hs ((Equiv.symm_apply_eq _).mpr h).symm
                simp [hr]
              · intro hm; exact False.elim (hm (Finset.mem_univ _))
            · intro x' _ hx'
              refine Finset.sum_eq_zero fun s _ => ?_
              simp [hx'.symm]
            · intro hm; exact False.elim (hm (Finset.mem_univ _))
          · intro s _ hs
            have hr : r₂ ≠ shiftPerm a s := fun h => hs ((Equiv.symm_apply_eq _).mpr h).symm
            simp [hr]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun s _ => ?_
          simp [hy'.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      simp_rw [h_entry, ← Finset.mul_sum, sum_roots_of_unity_fin hd_ge1]
      by_cases hr : r₁ = r₂
      · subst hr
        simp only [↓reduceIte, mul_one, ← Finset.sum_mul]
        -- Reindex `a ↦ (shiftPerm a).symm r₁`!
        let eShift : Fin d ≃ Fin d :=
          { toFun := fun a => (shiftPerm a).symm r₁
            invFun := fun s => ⟨(r₁.1 + (d - s.1)) % d,
              Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one hd_ge1)⟩
            left_inv := fun a => by
              ext
              change (r₁.1 + (d - ((r₁.1 + (d - a.1 % d)) % d))) % d = a.1
              have ha_lt : a.1 < d := a.2
              have hr_lt : r₁.1 < d := r₁.2
              rw [Nat.mod_eq_of_lt ha_lt]
              by_cases har : a.1 ≤ r₁.1
              · have h1 : r₁.1 + (d - a.1) = (r₁.1 - a.1) + d := by omega
                have h2 : r₁.1 - a.1 < d := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
                have h3 : r₁.1 + (d - (r₁.1 - a.1)) = a.1 + d := by omega
                rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
              · have h1 : r₁.1 + (d - a.1) < d := by omega
                rw [Nat.mod_eq_of_lt h1]
                have h2 : r₁.1 + (d - (r₁.1 + (d - a.1))) = a.1 := by omega
                rw [h2, Nat.mod_eq_of_lt ha_lt]
            right_inv := fun s => by
              ext
              change (r₁.1 + (d - ((r₁.1 + (d - s.1)) % d) % d)) % d = s.1
              have hs_lt : s.1 < d := s.2
              have hr_lt : r₁.1 < d := r₁.2
              rw [Nat.mod_mod]
              by_cases hsr : s.1 ≤ r₁.1
              · have h1 : r₁.1 + (d - s.1) = (r₁.1 - s.1) + d := by omega
                have h2 : r₁.1 - s.1 < d := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
                have h3 : r₁.1 + (d - (r₁.1 - s.1)) = s.1 + d := by omega
                rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
              · have h1 : r₁.1 + (d - s.1) < d := by omega
                rw [Nat.mod_eq_of_lt h1]
                have h2 : r₁.1 + (d - (r₁.1 + (d - s.1))) = s.1 := by omega
                rw [h2, Nat.mod_eq_of_lt hs_lt] }
        have hsum_a : (∑ a : Fin d, M (x, (shiftPerm a).symm r₁) (y, (shiftPerm a).symm r₁)) =
            ∑ s : Fin d, M (x, s) (y, s) :=
          eShift.sum_comp (fun s => M (x, s) (y, s))
        rw [hsum_a, hM_tr x y]
        push_cast; ring
      · have hne_a : ∀ a : Fin d, (shiftPerm a).symm r₁ ≠ (shiftPerm a).symm r₂ :=
          fun a h => hr ((shiftPerm a).symm.injective h)
        simp [hr, hne_a]
    -- Apply `petzMoment_fintype_sum_ge` to the `d^2` isometric images `(weylU ab * V)`:
    have hiso_ab : ∀ ab : Fin d × Fin d, (weylU ab * V)ᴴ * (weylU ab * V) = 1 := by
      intro ab
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (weylU ab)ᴴ,
        hweyl_unit ab, Matrix.one_mul, hV]
    let A_ab : Fin d × Fin d → Matrix (idx₂ × Fin d) (idx₂ × Fin d) ℂ :=
      fun ab => (weylU ab * V) * A * (weylU ab * V)ᴴ
    let B_ab : Fin d × Fin d → Matrix (idx₂ × Fin d) (idx₂ × Fin d) ℂ :=
      fun ab => (weylU ab * V) * B * (weylU ab * V)ᴴ
    have hA_ab : ∀ ab, (A_ab ab).PosSemidef := fun ab => hA.mul_mul_conjTranspose_same _
    have hB_ab : ∀ ab, (B_ab ab).PosSemidef := fun ab => hB.mul_mul_conjTranspose_same _
    have h_sum_ineq := petzMoment_fintype_sum_ge A_ab B_ab hA_ab hB_ab ht
    have hLHS_sum : (∑ ab : Fin d × Fin d, petzMoment (A_ab ab) (B_ab ab) t) =
        ((d : ℝ) ^ 2) * petzMoment A B t := by
      have hconst : ∀ ab, petzMoment (A_ab ab) (B_ab ab) t =
          petzMoment A B t := fun ab => petzMoment_isometry_conj (hiso_ab ab) hA hB t
      simp_rw [hconst]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, sq]
    -- Compute `petzMoment` of `(d : ℂ) • (Φ(A) ⊗ 1)` and `(d : ℂ) • (Φ(B) ⊗ 1)`:
    have hkron_psd : ∀ {P : Matrix idx₂ idx₂ ℂ} (hP : P.PosSemidef),
        (Matrix.kroneckerMap (· * ·) P (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
      intro P hP
      let SP := CFC.sqrt P
      have hSP_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
      have hfac : Matrix.kroneckerMap (· * ·) P (1 : Matrix (Fin d) (Fin d) ℂ) =
          (Matrix.kroneckerMap (· * ·) SP (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ *
          Matrix.kroneckerMap (· * ·) SP (1 : Matrix (Fin d) (Fin d) ℂ) := by
        rw [kronecker_conjTranspose', kronecker_mul_kronecker', hSP_herm.eq,
          CFC.sqrt_mul_sqrt_self P hP.nonneg, Matrix.conjTranspose_one, Matrix.one_mul]
      rw [hfac]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hkron_rpow : ∀ {P : Matrix idx₂ idx₂ ℂ} (hP : P.PosSemidef) (s : ℝ),
        psdRpow (Matrix.kroneckerMap (· * ·) P (1 : Matrix (Fin d) (Fin d) ℂ))
          (hkron_psd hP) s =
        Matrix.kroneckerMap (· * ·) (psdRpow P hP s) (1 : Matrix (Fin d) (Fin d) ℂ) := by
      intro P hP s
      let hHP := hP.isHermitian
      have hUP_mem : (hHP.eigenvectorUnitary : Matrix idx₂ idx₂ ℂ) ∈ Matrix.unitaryGroup idx₂ ℂ :=
        hHP.eigenvectorUnitary.2
      have hP_spec : P = (hHP.eigenvectorUnitary : Matrix idx₂ idx₂ ℂ) *
          diagonal (fun i => ((hHP.eigenvalues i : ℝ) : ℂ)) *
          (hHP.eigenvectorUnitary : Matrix idx₂ idx₂ ℂ)ᴴ := by
        have h := hHP.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
      obtain ⟨evP, hevP⟩ : ∃ evP : idx₂ → ℝ, evP = hHP.eigenvalues := ⟨_, rfl⟩
      obtain ⟨UP, hUP_eq⟩ : ∃ UP : Matrix idx₂ idx₂ ℂ, UP = hHP.eigenvectorUnitary := ⟨_, rfl⟩
      rw [← hevP, ← hUP_eq] at hP_spec; rw [← hUP_eq] at hUP_mem
      let UK := Matrix.kroneckerMap (· * ·) UP (1 : Matrix (Fin d) (Fin d) ℂ)
      have hUK_mem : UK ∈ Matrix.unitaryGroup (idx₂ × Fin d) ℂ :=
        unitary_kronecker' hUP_mem (Submonoid.one_mem _)
      have hK_spec : Matrix.kroneckerMap (· * ·) P (1 : Matrix (Fin d) (Fin d) ℂ) =
          UK * diagonal (fun p : idx₂ × Fin d => (evP p.1 : ℂ)) * UKᴴ := by
        dsimp only [UK]
        have hdiag : diagonal (fun p : idx₂ × Fin d => (evP p.1 : ℂ)) =
            Matrix.kroneckerMap (· * ·) (diagonal (fun i => (evP i : ℂ)))
              (1 : Matrix (Fin d) (Fin d) ℂ) := by
          ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
          by_cases h : (i₁, r₁) = (i₂, r₂)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [Matrix.kroneckerMap_apply]
          · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply, Matrix.one_apply]
            by_cases hi : i₁ = i₂
            · subst hi; have hr : r₁ ≠ r₂ := fun hr => h (Prod.ext rfl hr); simp [hr]
            · simp [hi]
        rw [hdiag, kronecker_conjTranspose', kronecker_mul_kronecker', kronecker_mul_kronecker',
          ← hP_spec, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
      rw [psdRpow_eq_of_unitary_diag _ hUK_mem _ hK_spec s,
          psdRpow_eq_of_unitary_diag hP hUP_mem evP hP_spec s]
      dsimp only [UK]
      have hdiag' : diagonal (fun p : idx₂ × Fin d =>
          ((if 0 < evP p.1 then (evP p.1) ^ s else 0 : ℝ) : ℂ)) =
          Matrix.kroneckerMap (· * ·)
            (diagonal (fun i => ((if 0 < evP i then (evP i) ^ s else 0 : ℝ) : ℂ)))
            (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
        by_cases h : (i₁, r₁) = (i₂, r₂)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [Matrix.kroneckerMap_apply]
        · simp only [Matrix.diagonal_apply_ne _ h, Matrix.kroneckerMap_apply, Matrix.one_apply]
          by_cases hi : i₁ = i₂
          · subst hi; have hr : r₁ ≠ r₂ := fun hr => h (Prod.ext rfl hr); simp [hr]
          · simp [hi]
      rw [hdiag', kronecker_conjTranspose', kronecker_mul_kronecker', kronecker_mul_kronecker',
        Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
    have hRHS_sum : petzMoment (∑ ab, A_ab ab) (∑ ab, B_ab ab) t =
        ((d : ℝ) ^ 2) * petzMoment (Φ.apply A) (Φ.apply B) t := by
      rw [htwirl A, htwirl B,
        petzMoment_smul (hkron_psd (Φ.apply_posSemidef hA)) (hkron_psd (Φ.apply_posSemidef hB)) hd_pos t,
        petzMoment_eq_psdRpow (hkron_psd (Φ.apply_posSemidef hA)) (hkron_psd (Φ.apply_posSemidef hB)) t,
        petzMoment_eq_psdRpow (Φ.apply_posSemidef hA) (Φ.apply_posSemidef hB) t,
        hkron_rpow (Φ.apply_posSemidef hA) t, hkron_rpow (Φ.apply_posSemidef hB) (1 - t),
        kronecker_mul_kronecker', Matrix.one_mul, Matrix.trace_kronecker]
      have htr1 : (1 : Matrix (Fin d) (Fin d) ℂ).trace = ((d : ℝ) : ℂ) := by
        simp [Matrix.trace]
      rw [htr1, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re]
      ring
    rw [hLHS_sum, hRHS_sum] at h_sum_ineq
    have hd_sq_pos : 0 < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
    exact le_of_mul_le_mul_left h_sum_ineq hd_sq_pos

/-- Multiplicativity of `petzMoment` under tensor powers. -/
lemma petzMoment_tensorPowerMat {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (n : ℕ) (t : ℝ) :
    petzMoment (tensorPowerMat A n) (tensorPowerMat B n) t =
      (petzMoment A B t) ^ n := by
  rw [petzMoment_eq_psdRpow (tensorPowerMat_posSemidef hA n) (tensorPowerMat_posSemidef hB n) t,
      petzMoment_eq_psdRpow hA hB t,
      psdRpow_tensorPowerMat A hA n t, psdRpow_tensorPowerMat B hB n (1 - t),
      tensorPowerMat_mul, tensorPowerMat_trace]
  let z : ℂ := (psdRpow A hA t * psdRpow B hB (1 - t)).trace
  have hz_im : z.im = 0 := by
    let SA := CFC.sqrt (psdRpow A hA t)
    have hSA_herm : SAᴴ = SA :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (psdRpow A hA t))).isHermitian.eq
    have hSAA : SA * SA = psdRpow A hA t :=
      CFC.sqrt_mul_sqrt_self (psdRpow A hA t) (psdRpow_posSemidef A hA t).nonneg
    have hcyc : z = (SA * psdRpow B hB (1 - t) * SAᴴ).trace := by
      symm
      rw [hSA_herm, Matrix.trace_mul_comm (SA * psdRpow B hB (1 - t)) SA,
        ← Matrix.mul_assoc, hSAA]
    rw [hcyc]
    exact posSemidef_trace_im_zero ((psdRpow_posSemidef B hB (1 - t)).mul_mul_conjTranspose_same SA)
  have hz_eq : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hz_im]
  change (z ^ n).re = (z.re) ^ n
  rw [hz_eq, ← Complex.ofReal_pow]
  simp only [Complex.ofReal_re]

/-! ## 4. Simultaneous Two-Dimensional Rank-One Decomposition and `W_n(t)` Sandwich -/

/-- `matRpow` on a positive scalar multiple of a unit-vector rank-one projection `vecProj u`. -/
lemma matRpow_smul_vecProj {idx : Type*} [Fintype idx] [DecidableEq idx]
    {u : idx → ℂ} (hu : star u ⬝ᵥ u = 1) {p : ℝ} (hp : 0 ≤ p) {s : ℝ} (hs : 0 < s) :
    matRpow ((p : ℂ) • vecProj u) s = ((p ^ s : ℝ) : ℂ) • vecProj u := by
  let V : Matrix idx (Fin 1) ℂ := Matrix.of fun i _ => u i
  have hV : Vᴴ * V = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hu
  have hM1_psd : ((p : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast hp)
  have hconj : V * ((p : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * Vᴴ = (p : ℂ) • vecProj u := by
    ext i j
    simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, vecProj_apply]
    ring
  have h1_spec : (p : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) * diagonal (fun _ : Fin 1 => (p : ℂ)) *
        (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ := by
    ext a b; fin_cases a; fin_cases b; simp
  have hrpow1 : psdRpow ((p : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) hM1_psd s =
      ((p ^ s : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [psdRpow_eq_of_unitary_diag hM1_psd (Submonoid.one_mem _) (fun _ => p) h1_spec s]
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.diagonal_apply_eq,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    by_cases hpos : 0 < p
    · simp [hpos]
    · have hp0 : p = 0 := le_antisymm (not_lt.mp hpos) hp
      simp [hp0, Real.zero_rpow hs.ne']
  have hpsd_u : ((p : ℂ) • vecProj u).PosSemidef := by
    rw [← hconj]; exact hM1_psd.mul_mul_conjTranspose_same V
  rw [matRpow_eq_psdRpow hpsd_u s]
  have hiso := psdRpow_isometry_conj hV hM1_psd s
  have hcongr : psdRpow ((p : ℂ) • vecProj u) hpsd_u s =
      psdRpow (V * ((p : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * Vᴴ)
        (hM1_psd.mul_mul_conjTranspose_same V) s := by
    rw [← matRpow_eq_psdRpow hpsd_u s, ← matRpow_eq_psdRpow _ s, hconj]
  rw [hcongr, hiso, hrpow1, Matrix.mul_smul, Matrix.smul_mul]
  have hVV : V * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Vᴴ = vecProj u := by
    simpa using (by simpa [one_smul] using
      (show V * (((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * Vᴴ = ((1 : ℝ) : ℂ) • vecProj u from by
        ext i j; simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, vecProj_apply]))
  rw [hVV]

lemma vecProj_mul_vecProj_trace {idx : Type*} [Fintype idx] (u v : idx → ℂ) :
    (vecProj u * vecProj v).trace = ((‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (vecProj u * vecProj v).trace = star (star u ⬝ᵥ v) * (star u ⬝ᵥ v) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecProj_apply, dotProduct,
      Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma petzMoment_rankOne {idx : Type*} [Fintype idx] [DecidableEq idx]
    {u v : idx → ℂ} (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    petzMoment ((p : ℂ) • vecProj u) ((q : ℂ) • vecProj v) t =
      ‖star u ⬝ᵥ v‖ ^ 2 * p ^ t * q ^ (1 - t) := by
  have ht' : 0 < 1 - t := sub_pos.mpr ht.2
  unfold petzMoment
  rw [matRpow_smul_vecProj hu hp ht.1, matRpow_smul_vecProj hv hq ht',
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, vecProj_mul_vecProj_trace,
    smul_eq_mul]
  norm_cast
  ring

/-- `1 × 1` Petz moment and `2 × 2` block-PSD geometric witness on `Matrix (Fin 1) (Fin 1) ℂ`. -/
lemma petzMoment_fin1_and_witness {ρ₁ σ₁ : Matrix (Fin 1) (Fin 1) ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (ρ₁ 0 0).re ∧ 0 ≤ (σ₁ 0 0).re ∧
    petzMoment ρ₁ σ₁ t = ((ρ₁ 0 0).re) ^ t * ((σ₁ 0 0).re) ^ (1 - t) ∧
    ∃ E₁ : Matrix (Fin 1) (Fin 1) ℂ,
      E₁.PosSemidef ∧
      (Matrix.fromBlocks ρ₁ E₁ E₁ σ₁).PosSemidef ∧
      E₁.trace.re = Real.sqrt ((ρ₁ 0 0).re * (σ₁ 0 0).re) := by
  let e₀ : Fin 1 → ℂ := fun _ => 1
  have he₀ : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct]
  have h1_proj : vecProj e₀ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b; fin_cases a; fin_cases b; simp [vecProj_apply, e₀]
  have h_scalar : ∀ {M : Matrix (Fin 1) (Fin 1) ℂ}, M.PosSemidef →
      0 ≤ (M 0 0).re ∧ M = (((M 0 0).re : ℝ) : ℂ) • vecProj e₀ := by
    intro M hM
    have hq := hM.re_dotProduct_nonneg e₀
    have him := herm_quad_im_zero hM.isHermitian e₀
    have hval : star e₀ ⬝ᵥ (M *ᵥ e₀) = M 0 0 := by simp [e₀, dotProduct, Matrix.mulVec]
    rw [hval] at hq him
    refine ⟨hq, ?_⟩
    rw [h1_proj]
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    apply Complex.ext <;> simp [him]
  obtain ⟨hp₀, hρ_eq⟩ := h_scalar hρ₁
  obtain ⟨hq₀, hσ_eq⟩ := h_scalar hσ₁
  let p₀ := (ρ₁ 0 0).re
  let q₀ := (σ₁ 0 0).re
  refine ⟨hp₀, hq₀, ?_, ?_⟩
  · conv_lhs => rw [hρ_eq, hσ_eq]
    rw [petzMoment_rankOne he₀ he₀ hp₀ hq₀ ht, he₀]
    simp
  · let E₁ : Matrix (Fin 1) (Fin 1) ℂ := ((Real.sqrt (p₀ * q₀) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    refine ⟨E₁, Matrix.PosSemidef.one.smul (by exact_mod_cast Real.sqrt_nonneg _), ?_, ?_⟩
    · let L : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
        Matrix.fromBlocks (((Real.sqrt p₀ : ℝ) : ℂ) • 1) 0 (((Real.sqrt q₀ : ℝ) : ℂ) • 1) 0
      have hLL : L * Lᴴ = Matrix.fromBlocks ρ₁ E₁ E₁ σ₁ := by
        dsimp only [L, E₁]
        rw [hρ_eq, hσ_eq, h1_proj, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
        simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          RCLike.star_def, Complex.conj_ofReal, Matrix.mul_zero, add_zero,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        have h1 : ((Real.sqrt p₀ : ℝ) : ℂ) * ((Real.sqrt p₀ : ℝ) : ℂ) = (p₀ : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt hp₀
        have h2 : ((Real.sqrt p₀ : ℝ) : ℂ) * ((Real.sqrt q₀ : ℝ) : ℂ) =
            ((Real.sqrt (p₀ * q₀) : ℝ) : ℂ) := by
          norm_cast; exact (Real.sqrt_mul hp₀ q₀).symm
        have h3 : ((Real.sqrt q₀ : ℝ) : ℂ) * ((Real.sqrt p₀ : ℝ) : ℂ) =
            ((Real.sqrt (p₀ * q₀) : ℝ) : ℂ) := by
          rw [mul_comm, h2]
        have h4 : ((Real.sqrt q₀ : ℝ) : ℂ) * ((Real.sqrt q₀ : ℝ) : ℂ) = (q₀ : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt hq₀
        rw [h1, h2, h3, h4]
      rw [← hLL]
      exact Matrix.posSemidef_self_mul_conjTranspose L
    · simp [E₁, p₀, q₀, Matrix.trace]

/-- Matrix Hölder bound `petzMoment A B t ≤ (Tr A)^t (Tr B)^{1-t}` for `A, B ≥ 0`, `t ∈ (0, 1)`,
proved via `petzMoment_le_cptp` applied to the quantum trace channel `idx → Fin 1`. -/
lemma petzMoment_le_trace_rpow {idx : Type*} [Fintype idx] [DecidableEq idx]
    {A B : Matrix idx idx ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    petzMoment A B t ≤ (A.trace.re) ^ t * (B.trace.re) ^ (1 - t) := by
  let e := Fintype.equivFin idx
  let Φ_tr : CPTPMap idx (Fin 1) :=
    { krausLen := Fintype.card idx
      kraus := fun r => Matrix.of fun _ j => if j = e.symm r then 1 else 0
      trace_preserving := by
        ext i j
        rw [← e.sum_comp]
        simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_unique, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j <;> simp [hij, eq_comm]
        · intro k _ hki; simp [hki.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ i)) }
  have htr_apply : ∀ X : Matrix idx idx ℂ, (Φ_tr.apply X 0 0) = X.trace := by
    intro X
    change (∑ r : Fin (Fintype.card idx),
      (Matrix.of fun (_ : Fin 1) j => if j = e.symm r then (1 : ℂ) else 0) * X *
      (Matrix.of fun (_ : Fin 1) j => if j = e.symm r then (1 : ℂ) else 0)ᴴ) 0 0 = X.trace
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hm; exact False.elim (hm (Finset.mem_univ i))
    · intro k _ hki; simp [hki]
    · intro hm; exact False.elim (hm (Finset.mem_univ i))
  have hdpi := petzMoment_le_cptp Φ_tr hA hB ht
  obtain ⟨_, _, h1, _⟩ := petzMoment_fin1_and_witness (Φ_tr.apply_posSemidef hA)
    (Φ_tr.apply_posSemidef hB) ht
  rw [h1, htr_apply A, htr_apply B] at hdpi
  exact hdpi

private lemma sum_blockEmbed_mul_sum_blockEmbed {K : ℕ} (d : Fin K → ℕ)
    (M N : ∀ ℓ : Fin K, Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℂ) :
    (∑ ℓ : Fin K, blockEmbed d ℓ * M ℓ * (blockEmbed d ℓ)ᴴ) *
    (∑ ℓ' : Fin K, blockEmbed d ℓ' * N ℓ' * (blockEmbed d ℓ')ᴴ) =
    ∑ ℓ : Fin K, blockEmbed d ℓ * (M ℓ * N ℓ) * (blockEmbed d ℓ)ᴴ := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single ℓ]
  · calc (blockEmbed d ℓ * M ℓ * (blockEmbed d ℓ)ᴴ) *
          (blockEmbed d ℓ * N ℓ * (blockEmbed d ℓ)ᴴ)
        = blockEmbed d ℓ * M ℓ * ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ) *
            N ℓ * (blockEmbed d ℓ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = blockEmbed d ℓ * (M ℓ * N ℓ) * (blockEmbed d ℓ)ᴴ := by
          rw [blockEmbed_conjTranspose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · intro ℓ' _ hne
    calc (blockEmbed d ℓ * M ℓ * (blockEmbed d ℓ)ᴴ) *
          (blockEmbed d ℓ' * N ℓ' * (blockEmbed d ℓ')ᴴ)
        = blockEmbed d ℓ * M ℓ * ((blockEmbed d ℓ)ᴴ * blockEmbed d ℓ') *
            N ℓ' * (blockEmbed d ℓ')ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [blockEmbed_conjTranspose_mul_of_ne d hne.symm, Matrix.mul_zero,
            Matrix.zero_mul, Matrix.zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ ℓ))

set_option maxHeartbeats 600000 in
private lemma matRpow_encTotal_eq_sum {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {K : ℕ} {d : Fin K → ℕ}
    (Ch : BlockDiagChannel idx₁ idx₂ K d)
    {X : Matrix idx₁ idx₁ ℂ} (hX : X.PosSemidef) (s : ℝ) :
    matRpow (Ch.encTotal.apply X) s =
      ∑ ℓ : Fin K, blockEmbed d ℓ * matRpow ((Ch.enc ℓ).apply X) s * (blockEmbed d ℓ)ᴴ := by
  have hX_blk : ∀ ℓ : Fin K, ((Ch.enc ℓ).apply X).PosSemidef :=
    fun ℓ => (Ch.enc ℓ).apply_posSemidef hX
  let U_blk : ∀ ℓ : Fin K, Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℂ :=
    fun ℓ => ((hX_blk ℓ).isHermitian.eigenvectorUnitary : Matrix (Fin (d ℓ)) (Fin (d ℓ)) ℂ)
  let ev_blk : ∀ ℓ : Fin K, Fin (d ℓ) → ℝ :=
    fun ℓ => (hX_blk ℓ).isHermitian.eigenvalues
  let U : Matrix (BlockDiagIdx d) (BlockDiagIdx d) ℂ :=
    ∑ ℓ : Fin K, blockEmbed d ℓ * U_blk ℓ * (blockEmbed d ℓ)ᴴ
  have hUH : Uᴴ = ∑ ℓ : Fin K, blockEmbed d ℓ * (U_blk ℓ)ᴴ * (blockEmbed d ℓ)ᴴ := by
    dsimp only [U]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hU_mem : U ∈ Matrix.unitaryGroup (BlockDiagIdx d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Uᴴ * U = 1
    rw [hUH]
    dsimp only [U]
    rw [sum_blockEmbed_mul_sum_blockEmbed]
    have hUU : ∀ ℓ : Fin K, (U_blk ℓ)ᴴ * U_blk ℓ = 1 :=
      fun ℓ => Unitary.star_mul_self_of_mem (hX_blk ℓ).isHermitian.eigenvectorUnitary.2
    simp_rw [hUU, Matrix.mul_one]
    exact sum_blockEmbed_mul_conjTranspose d
  have hdiag_sum : ∀ (g : ∀ ℓ : Fin K, Fin (d ℓ) → ℝ),
      U * diagonal (fun p : BlockDiagIdx d => ((g p.1 p.2 : ℝ) : ℂ)) * Uᴴ =
      ∑ ℓ : Fin K, blockEmbed d ℓ *
        (U_blk ℓ * diagonal (fun i => ((g ℓ i : ℝ) : ℂ)) * (U_blk ℓ)ᴴ) *
        (blockEmbed d ℓ)ᴴ := by
    intro g
    have hD_eq : diagonal (fun p : BlockDiagIdx d => ((g p.1 p.2 : ℝ) : ℂ)) =
        ∑ ℓ : Fin K, blockEmbed d ℓ * diagonal (fun i => ((g ℓ i : ℝ) : ℂ)) * (blockEmbed d ℓ)ᴴ := by
      rw [sum_blockEmbed_conj_eq_blockDiagonal']
      ext ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩
      by_cases hℓ : ℓ₁ = ℓ₂
      · subst hℓ
        by_cases hi : i₁ = i₂ <;> simp [Matrix.blockDiagonal'_apply, hi]
      · have hne : (⟨ℓ₁, i₁⟩ : BlockDiagIdx d) ≠ ⟨ℓ₂, i₂⟩ := fun h => hℓ (congr_arg Sigma.fst h)
        simp [Matrix.diagonal_apply_ne _ hne, Matrix.blockDiagonal'_apply, hℓ]
    rw [hD_eq, hUH]
    dsimp only [U]
    rw [sum_blockEmbed_mul_sum_blockEmbed, sum_blockEmbed_mul_sum_blockEmbed]
  have hX_spec : Ch.encTotal.apply X =
      U * diagonal (fun p : BlockDiagIdx d => ((ev_blk p.1 p.2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hdiag_sum ev_blk, Ch.encTotal_apply X]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hsp := (hX_blk ℓ).isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    have hsp' : (Ch.enc ℓ).apply X =
        U_blk ℓ * diagonal (fun i => ((ev_blk ℓ i : ℝ) : ℂ)) * (U_blk ℓ)ᴴ := hsp
    rw [hsp']
  rw [matRpow_eq_psdRpow (Ch.encTotal.apply_posSemidef hX) s,
    psdRpow_eq_of_unitary_diag (Ch.encTotal.apply_posSemidef hX) hU_mem
      (fun p => ev_blk p.1 p.2) hX_spec s]
  have h_fn : (fun p : BlockDiagIdx d =>
      ((if 0 < ev_blk p.1 p.2 then (ev_blk p.1 p.2) ^ s else 0 : ℝ) : ℂ)) =
      (fun p : BlockDiagIdx d =>
        ((((fun ℓ i => if 0 < ev_blk ℓ i then (ev_blk ℓ i) ^ s else 0) p.1 p.2 : ℝ) : ℂ))) := rfl
  rw [h_fn, hdiag_sum (fun ℓ i => if 0 < ev_blk ℓ i then (ev_blk ℓ i) ^ s else 0)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [matRpow_eq_psdRpow (hX_blk ℓ) s]
  have hsp := (hX_blk ℓ).isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  have hsp' : (Ch.enc ℓ).apply X =
      U_blk ℓ * diagonal (fun i => ((ev_blk ℓ i : ℝ) : ℂ)) * (U_blk ℓ)ᴴ := hsp
  rw [psdRpow_eq_of_unitary_diag (hX_blk ℓ) (hX_blk ℓ).isHermitian.eigenvectorUnitary.2
    (ev_blk ℓ) hsp' s]

/-- Additivity of `petzMoment` across the blocks of `BlockDiagChannel.encTotal`. -/
lemma petzMoment_encTotal_eq_sum {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {K : ℕ} {d : Fin K → ℕ}
    (Ch : BlockDiagChannel idx₁ idx₂ K d)
    {A B : Matrix idx₁ idx₁ ℂ} (hA : A.PosSemidef) (hB : A.PosSemidef → B.PosSemidef) (t : ℝ) :
    petzMoment (Ch.encTotal.apply A) (Ch.encTotal.apply B) t =
      ∑ ℓ : Fin K, petzMoment ((Ch.enc ℓ).apply A) ((Ch.enc ℓ).apply B) t := by
  have hB' := hB hA
  unfold petzMoment
  rw [matRpow_encTotal_eq_sum Ch hA t, matRpow_encTotal_eq_sum Ch hB' (1 - t),
    sum_blockEmbed_mul_sum_blockEmbed, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Matrix.trace_mul_cycle (blockEmbed d ℓ) _ (blockEmbed d ℓ)ᴴ,
    blockEmbed_conjTranspose_mul_self, Matrix.one_mul]

/-- Kernel propagation through a `CPMap`: if `B.PosDef` and `A.PosSemidef`, then
`ker(E(B)) ≤ ker(E(A))` (`E(B) *ᵥ x = 0 → E(A) *ᵥ x = 0`). -/
lemma cpMap_ker_sub_of_posDef {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (E : CPMap idx₁ idx₂) {A B : Matrix idx₁ idx₁ ℂ}
    (_hA : A.PosSemidef) (hB : B.PosDef) {x : idx₂ → ℂ}
    (hx : E.apply B *ᵥ x = 0) :
    E.apply A *ᵥ x = 0 := by
  have hterm_re : ∀ (M : Matrix idx₁ idx₁ ℂ) (r : Fin E.krausLen),
      star x ⬝ᵥ ((E.kraus r * M * (E.kraus r)ᴴ) *ᵥ x) =
      star ((E.kraus r)ᴴ *ᵥ x) ⬝ᵥ (M *ᵥ ((E.kraus r)ᴴ *ᵥ x)) := by
    intro M r
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hsumB : (∑ r : Fin E.krausLen,
      (star ((E.kraus r)ᴴ *ᵥ x) ⬝ᵥ (B *ᵥ ((E.kraus r)ᴴ *ᵥ x))).re) = 0 := by
    have h0 : (star x ⬝ᵥ (E.apply B *ᵥ x)).re = 0 := by simp [hx]
    unfold CPMap.apply at h0
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at h0
    simpa only [hterm_re B] using h0
  have h_each_zero : ∀ r : Fin E.krausLen, (E.kraus r)ᴴ *ᵥ x = 0 := by
    intro r
    by_contra hne
    have hpos : 0 < (star ((E.kraus r)ᴴ *ᵥ x) ⬝ᵥ (B *ᵥ ((E.kraus r)ᴴ *ᵥ x))).re :=
      (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hne)).1
    have hle := Finset.single_le_sum
      (f := fun s : Fin E.krausLen => (star ((E.kraus s)ᴴ *ᵥ x) ⬝ᵥ (B *ᵥ ((E.kraus s)ᴴ *ᵥ x))).re)
      (fun s _ => hB.posSemidef.re_dotProduct_nonneg _)
      (Finset.mem_univ r)
    linarith
  unfold CPMap.apply
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_each_zero r,
    Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma fin2_posSemidef_spectral_decomp {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef) :
    ∃ (b₀ b₁ : Fin 2 → ℂ) (ev₀ ev₁ : ℝ),
      0 ≤ ev₀ ∧ 0 ≤ ev₁ ∧
      star b₀ ⬝ᵥ b₀ = 1 ∧ star b₁ ⬝ᵥ b₁ = 1 ∧ star b₀ ⬝ᵥ b₁ = 0 ∧
      vecProj b₀ + vecProj b₁ = 1 ∧
      M = (ev₀ : ℂ) • vecProj b₀ + (ev₁ : ℂ) • vecProj b₁ := by
  let hH := hM.isHermitian
  let U : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  let b₀ : Fin 2 → ℂ := fun r => (hH.eigenvectorBasis 0).ofLp r
  let b₁ : Fin 2 → ℂ := fun r => (hH.eigenvectorBasis 1).ofLp r
  have ho00 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal 0 0
  have ho11 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal 1 1
  have ho01 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal 0 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at ho00 ho11 ho01
  have hUb : ∀ (r k : Fin 2), U r k = (hH.eigenvectorBasis k).ofLp r := fun _ _ => rfl
  have h1_eq : vecProj b₀ + vecProj b₁ = 1 := by
    rw [← hUU']
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.conjTranspose_apply, hUb, b₀, b₁, vecProj_apply]
  have hM_eq : M = ((hH.eigenvalues 0 : ℝ) : ℂ) • vecProj b₀ +
      ((hH.eigenvalues 1 : ℝ) : ℂ) • vecProj b₁ := by
    have hsp := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    conv_lhs => rw [hsp]
    ext i j
    change (U * diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ) i j = _
    rw [mul_diagonal_mul_conjTranspose_apply, Fin.sum_univ_two]
    simp [hUb, b₀, b₁, vecProj_apply, mul_assoc, mul_comm]
  exact ⟨b₀, b₁, hH.eigenvalues 0, hH.eigenvalues 1,
    hM.eigenvalues_nonneg 0, hM.eigenvalues_nonneg 1,
    by simpa [b₀] using ho00, by simpa [b₁] using ho11, by simpa [b₀, b₁] using ho01,
    h1_eq, hM_eq⟩

set_option maxHeartbeats 600000 in
/-- **Simultaneous Two-Dimensional Rank-One Decomposition**:
If `ρ₂, σ₂ : Matrix (Fin 2) (Fin 2) ℂ` are positive semidefinite and `ker(σ₂) ≤ ker(ρ₂)`,
then there exist unit vectors `u, v : Fin 2 → ℂ` and weights `p₁, p₂, q₁, q₂ ≥ 0` with
`p₂ * q₁ ≤ p₁ * q₂` such that `ρ₂ = p₁ • vecProj u + p₂ • vecProj v` and
`σ₂ = q₁ • vecProj u + q₂ • vecProj v`. -/
theorem exists_fin2_rankOne_decomp {ρ₂ σ₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (hker : ∀ x : Fin 2 → ℂ, σ₂ *ᵥ x = 0 → ρ₂ *ᵥ x = 0) :
    ∃ (u v : Fin 2 → ℂ) (p₁ p₂ q₁ q₂ : ℝ),
      star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧
      0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧
      p₂ * q₁ ≤ p₁ * q₂ ∧
      ρ₂ = (p₁ : ℂ) • vecProj u + (p₂ : ℂ) • vecProj v ∧
      σ₂ = (q₁ : ℂ) • vecProj u + (q₂ : ℂ) • vecProj v := by
  obtain ⟨b₀, b₁, ev₀, ev₁, hev₀_nn, hev₁_nn, hb₀, hb₁, hb₀₁, h1_b, hσ_sp⟩ :=
    fin2_posSemidef_spectral_decomp hσ₂
  have hb₁₀ : star b₁ ⬝ᵥ b₀ = 0 := by
    have h := congr_arg star hb₀₁
    simpa only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star,
      mul_comm, star_zero] using h
  have h_proj_mul_zero : ∀ {w₁ w₂ : Fin 2 → ℂ}, star w₁ ⬝ᵥ w₂ = 0 → vecProj w₁ *ᵥ w₂ = 0 := by
    intro w₁ w₂ h0
    ext i
    simp only [Matrix.mulVec, dotProduct, vecProj_apply, Pi.zero_apply, mul_assoc, ← Finset.mul_sum]
    have : (∑ j : Fin 2, star (w₁ j) * w₂ j) = star w₁ ⬝ᵥ w₂ := rfl
    rw [this, h0, mul_zero]
  -- Helper for rank-1 reduction when `ρ₂ *ᵥ w_ker = 0` on orthonormal basis `{w_act, w_ker}`:
  have h_rank1_of_ker : ∀ {w_act w_ker : Fin 2 → ℂ},
      star w_act ⬝ᵥ w_act = 1 → star w_ker ⬝ᵥ w_ker = 1 →
      vecProj w_act + vecProj w_ker = 1 →
      ρ₂ *ᵥ w_ker = 0 →
      ρ₂ = (((star w_act ⬝ᵥ (ρ₂ *ᵥ w_act)).re : ℝ) : ℂ) • vecProj w_act := by
    intro w_act w_ker _ _ hsum_1 hρ_ker
    have hρ_right : ρ₂ * vecProj w_ker = 0 := by
      ext i j
      simp only [Matrix.mul_apply, vecProj_apply, Matrix.zero_apply, ← mul_assoc, ← Finset.sum_mul]
      have : (∑ k : Fin 2, ρ₂ i k * w_ker k) = (ρ₂ *ᵥ w_ker) i := rfl
      rw [this, hρ_ker, Pi.zero_apply, zero_mul]
    have hρ_left : vecProj w_ker * ρ₂ = 0 := by
      have h := congr_arg Matrix.conjTranspose hρ_right
      rwa [Matrix.conjTranspose_mul, (vecProj_isHermitian w_ker).eq, hρ₂.isHermitian.eq,
        Matrix.conjTranspose_zero] at h
    calc ρ₂ = (vecProj w_act + vecProj w_ker) * ρ₂ * (vecProj w_act + vecProj w_ker) := by
          rw [hsum_1, Matrix.one_mul, Matrix.mul_one]
      _ = vecProj w_act * ρ₂ * vecProj w_act := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hρ_left, hρ_right,
            Matrix.mul_zero, add_zero]
      _ = (star w_act ⬝ᵥ (ρ₂ *ᵥ w_act)) • vecProj w_act := by
          ext i j
          simp only [Matrix.mul_apply, vecProj_apply, Matrix.smul_apply, smul_eq_mul,
            dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (((star w_act ⬝ᵥ (ρ₂ *ᵥ w_act)).re : ℝ) : ℂ) • vecProj w_act := by
          congr 1
          have him := herm_quad_im_zero hρ₂.isHermitian w_act
          apply Complex.ext
          · rfl
          · simpa only [Complex.ofReal_im] using him
  by_cases h0 : ev₀ = 0
  · by_cases h1 : ev₁ = 0
    · -- Both eigenvalues of `σ₂` vanish: `σ₂ = 0` and `ρ₂ = 0`:
      have hσ0 : σ₂ = 0 := by
        rw [hσ_sp, h0, h1]; simp
      have hρ0 : ρ₂ = 0 := by
        ext i j
        have hj : (ρ₂ *ᵥ Pi.single j 1) i = 0 := by
          rw [hker (Pi.single j 1) (by simp [hσ0])]; rfl
        fin_cases j <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hj
      refine ⟨b₀, b₁, 0, 0, 0, 0, hb₀, hb₁, le_rfl, le_rfl, le_rfl, le_rfl, by norm_num, ?_, ?_⟩
      · simp [hρ0]
      · simp [hσ0]
    · -- `ev₀ = 0 < ev₁`:
      have hev₁_pos : 0 < ev₁ := lt_of_le_of_ne hev₁_nn (Ne.symm h1)
      have hσ_b₀' : σ₂ *ᵥ b₀ = 0 := by
        rw [hσ_sp, h0, Complex.ofReal_zero, zero_smul, zero_add, Matrix.smul_mulVec,
          h_proj_mul_zero hb₁₀, smul_zero]
      have hρ_b₀ : ρ₂ *ᵥ b₀ = 0 := hker b₀ hσ_b₀'
      have hρ_eq := h_rank1_of_ker hb₁ hb₀ (by rw [add_comm]; exact h1_b) hρ_b₀
      let p₁ := (star b₁ ⬝ᵥ (ρ₂ *ᵥ b₁)).re
      have hp₁_nn : 0 ≤ p₁ := hρ₂.re_dotProduct_nonneg b₁
      refine ⟨b₁, b₀, p₁, 0, ev₁, 0, hb₁, hb₀, hp₁_nn, le_rfl, le_of_lt hev₁_pos, le_rfl,
        by norm_num, ?_, ?_⟩
      · simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hρ_eq
      · rw [hσ_sp, h0]; simp
  · by_cases h1 : ev₁ = 0
    · -- `0 < ev₀` and `ev₁ = 0`:
      have hev₀_pos : 0 < ev₀ := lt_of_le_of_ne hev₀_nn (Ne.symm h0)
      have hσ_b₁ : σ₂ *ᵥ b₁ = 0 := by
        rw [hσ_sp, h1, Complex.ofReal_zero, zero_smul, add_zero, Matrix.smul_mulVec,
          h_proj_mul_zero hb₀₁, smul_zero]
      have hρ_b₁ : ρ₂ *ᵥ b₁ = 0 := hker b₁ hσ_b₁
      have hρ_eq := h_rank1_of_ker hb₀ hb₁ h1_b hρ_b₁
      let p₁ := (star b₀ ⬝ᵥ (ρ₂ *ᵥ b₀)).re
      have hp₁_nn : 0 ≤ p₁ := hρ₂.re_dotProduct_nonneg b₀
      refine ⟨b₀, b₁, p₁, 0, ev₀, 0, hb₀, hb₁, hp₁_nn, le_rfl, le_of_lt hev₀_pos, le_rfl,
        by norm_num, ?_, ?_⟩
      · simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hρ_eq
      · rw [hσ_sp, h1]
    · -- Full-rank case `0 < ev₀` and `0 < ev₁` (`σ₂.PosDef`):
      have hev₀_pos : 0 < ev₀ := lt_of_le_of_ne hev₀_nn (Ne.symm h0)
      have hev₁_pos : 0 < ev₁ := lt_of_le_of_ne hev₁_nn (Ne.symm h1)
      have hσ_pd : σ₂.PosDef := by
        rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hσ₂]
        let σ_inv : Matrix (Fin 2) (Fin 2) ℂ :=
          ((ev₀⁻¹ : ℝ) : ℂ) • vecProj b₀ + ((ev₁⁻¹ : ℝ) : ℂ) • vecProj b₁
        have hmul_proj : ∀ {x y : Fin 2 → ℂ}, star x ⬝ᵥ y = 0 → vecProj x * vecProj y = 0 := by
          intro x y hxy; ext i j
          simp only [Matrix.mul_apply, vecProj_apply, Matrix.zero_apply]
          calc ∑ k : Fin 2, x i * star (x k) * (y k * star (y j))
              = x i * (∑ k : Fin 2, star (x k) * y k) * star (y j) := by
                simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            _ = 0 := by
                have : (∑ k : Fin 2, star (x k) * y k) = star x ⬝ᵥ y := rfl
                rw [this, hxy, mul_zero, zero_mul]
        have hmul_self : ∀ {x : Fin 2 → ℂ}, star x ⬝ᵥ x = 1 → vecProj x * vecProj x = vecProj x := by
          intro x hx; ext i j
          simp only [Matrix.mul_apply, vecProj_apply]
          calc ∑ k : Fin 2, x i * star (x k) * (x k * star (x j))
              = x i * (∑ k : Fin 2, star (x k) * x k) * star (x j) := by
                simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            _ = x i * star (x j) := by
                have : (∑ k : Fin 2, star (x k) * x k) = star x ⬝ᵥ x := rfl
                rw [this, hx, mul_one]
        have hinv : σ_inv * σ₂ = 1 := by
          dsimp only [σ_inv]
          rw [hσ_sp, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            hmul_self hb₀, hmul_self hb₁, hmul_proj hb₀₁, hmul_proj hb₁₀, smul_zero,
            add_zero, zero_add]
          have hc0 : (ev₀ : ℂ) * ((ev₀⁻¹ : ℝ) : ℂ) = 1 := by
            norm_cast; exact mul_inv_cancel₀ hev₀_pos.ne'
          have hc1 : (ev₁ : ℂ) * ((ev₁⁻¹ : ℝ) : ℂ) = 1 := by
            norm_cast; exact mul_inv_cancel₀ hev₁_pos.ne'
          rw [hc0, hc1, one_smul, one_smul, h1_b]
        intro x y hxy
        have h := congr_arg σ_inv.mulVec hxy
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
          Matrix.one_mulVec] at h
        exact h
      obtain ⟨_, hσ_mul, hσ_zero⟩ := posDef_psdRpow_props hσ_pd
      obtain ⟨S, hS_def⟩ : ∃ X, X = psdRpow σ₂ hσ₂ (1 / 2) := ⟨_, rfl⟩
      obtain ⟨S_inv, hSinv_def⟩ : ∃ X, X = psdRpow σ₂ hσ₂ (-1 / 2) := ⟨_, rfl⟩
      have hS_herm : S.IsHermitian := by
        rw [hS_def]; exact (psdRpow_posSemidef σ₂ hσ₂ (1 / 2)).isHermitian
      have hSinv_herm : S_inv.IsHermitian := by
        rw [hSinv_def]; exact (psdRpow_posSemidef σ₂ hσ₂ (-1 / 2)).isHermitian
      have hSSinv : S * S_inv = 1 := by rw [hS_def, hSinv_def, hσ_mul]; norm_num [hσ_zero]
      have hSinvS : S_inv * S = 1 := by rw [hSinv_def, hS_def, hσ_mul]; norm_num [hσ_zero]
      have hSS : S * S = σ₂ := by
        rw [hS_def, psdRpow_half_eq_sqrt σ₂ hσ₂]
        exact CFC.sqrt_mul_sqrt_self σ₂ hσ₂.nonneg
      clear hS_def hSinv_def
      let M := S_inv * ρ₂ * S_inv
      have hM_psd : M.PosSemidef := by
        have : M = S_inv * ρ₂ * S_invᴴ := by dsimp only [M]; rw [hSinv_herm.eq]
        rw [this]; exact hρ₂.mul_mul_conjTranspose_same S_inv
      obtain ⟨w₀, w₁, γ₀, γ₁, hγ₀_nn, hγ₁_nn, hw₀, hw₁, _, h1_w, hM_sp⟩ :=
        fin2_posSemidef_spectral_decomp hM_psd
      have hS_conj_proj : ∀ w : Fin 2 → ℂ, S * vecProj w * S = vecProj (S *ᵥ w) := by
        intro w; ext i j
        have hSw : star ((S *ᵥ w) j) = ∑ l : Fin 2, star (w l) * S l j := by
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
          refine Finset.sum_congr rfl fun l _ => ?_
          have hS_entry : star (S j l) = S l j := by
            simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS_herm.eq l) j
          rw [hS_entry, mul_comm]
        rw [vecProj_apply, hSw]
        simp only [Matrix.mul_apply, vecProj_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have hnorm_pos : ∀ {w : Fin 2 → ℂ}, star w ⬝ᵥ w = 1 →
          0 < ∑ i : Fin 2, ‖(S *ᵥ w) i‖ ^ 2 := by
        intro w hw
        by_contra hle
        have h0' : ∑ i : Fin 2, ‖(S *ᵥ w) i‖ ^ 2 = 0 :=
          le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ => sq_nonneg _)
        have hSw0 : S *ᵥ w = 0 :=
          (star_dotProduct_self_eq_zero_iff _).mp
            (by rw [star_dotProduct_self_eq_sum_norm_sq, h0', Complex.ofReal_zero])
        have hw0 : w = 0 := by
          calc w = 1 *ᵥ w := (Matrix.one_mulVec w).symm
            _ = S_inv *ᵥ (S *ᵥ w) := by rw [← hSinvS, Matrix.mulVec_mulVec]
            _ = 0 := by rw [hSw0, Matrix.mulVec_zero]
        simp [hw0] at hw
      let q₀_2 : ℝ := ∑ i : Fin 2, ‖(S *ᵥ w₀) i‖ ^ 2
      let q₁_2 : ℝ := ∑ i : Fin 2, ‖(S *ᵥ w₁) i‖ ^ 2
      have hq₀_pos : 0 < q₀_2 := hnorm_pos hw₀
      have hq₁_pos : 0 < q₁_2 := hnorm_pos hw₁
      let u₀ : Fin 2 → ℂ := ((1 / Real.sqrt q₀_2 : ℝ) : ℂ) • (S *ᵥ w₀)
      let u₁ : Fin 2 → ℂ := ((1 / Real.sqrt q₁_2 : ℝ) : ℂ) • (S *ᵥ w₁)
      have h_unit_proj : ∀ (w : Fin 2 → ℂ) (q : ℝ) (hq : 0 < q),
          q = ∑ i : Fin 2, ‖(S *ᵥ w) i‖ ^ 2 →
          let u := ((1 / Real.sqrt q : ℝ) : ℂ) • (S *ᵥ w)
          star u ⬝ᵥ u = 1 ∧ vecProj (S *ᵥ w) = (q : ℂ) • vecProj u := by
        intro w q hq hq_eq u
        have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
        constructor
        · dsimp only [u]
          rw [star_dotProduct_self_eq_sum_norm_sq]
          simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            mul_pow, ← Finset.mul_sum, ← hq_eq]
          norm_cast
          rw [Real.norm_of_nonneg (le_of_lt (one_div_pos.mpr hsq_pos)),
            _root_.one_div_pow, Real.sq_sqrt (le_of_lt hq),
            one_div_mul_cancel hq.ne']
        · ext i j
          dsimp only [u]
          simp only [vecProj_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
            RCLike.star_def, map_mul, Complex.conj_ofReal]
          have hcancel : (q : ℂ) * ((1 / Real.sqrt q : ℝ) : ℂ) * ((1 / Real.sqrt q : ℝ) : ℂ) = 1 := by
            norm_cast
            have : (1 / Real.sqrt q) * (1 / Real.sqrt q) = 1 / (Real.sqrt q * Real.sqrt q) := by ring
            rw [mul_assoc, this, Real.mul_self_sqrt (le_of_lt hq), mul_one_div_cancel hq.ne']
          calc (S *ᵥ w) i * (starRingEnd ℂ) ((S *ᵥ w) j)
              = ((q : ℂ) * ((1 / Real.sqrt q : ℝ) : ℂ) * ((1 / Real.sqrt q : ℝ) : ℂ)) *
                  ((S *ᵥ w) i * (starRingEnd ℂ) ((S *ᵥ w) j)) := by rw [hcancel, one_mul]
            _ = (q : ℂ) * ((((1 / Real.sqrt q : ℝ) : ℂ) * (S *ᵥ w) i) *
                  (((1 / Real.sqrt q : ℝ) : ℂ) * (starRingEnd ℂ) ((S *ᵥ w) j))) := by ring
      obtain ⟨hu₀, hproj₀⟩ := h_unit_proj w₀ q₀_2 hq₀_pos rfl
      obtain ⟨hu₁, hproj₁⟩ := h_unit_proj w₁ q₁_2 hq₁_pos rfl
      have hρ_decomp : ρ₂ = ((γ₀ * q₀_2 : ℝ) : ℂ) • vecProj u₀ +
          ((γ₁ * q₁_2 : ℝ) : ℂ) • vecProj u₁ := by
        have hSMS : S * M * S = ρ₂ := by
          dsimp only [M]
          calc S * (S_inv * ρ₂ * S_inv) * S = (S * S_inv) * ρ₂ * (S_inv * S) := by
                simp [Matrix.mul_assoc]
            _ = ρ₂ := by rw [hSSinv, hSinvS, Matrix.one_mul, Matrix.mul_one]
        rw [← hSMS]
        change M = (γ₀ : ℂ) • vecProj w₀ + (γ₁ : ℂ) • vecProj w₁ at hM_sp
        rw [hM_sp, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, hS_conj_proj, hproj₀, hproj₁, smul_smul,
          ← Complex.ofReal_mul]
        rfl
      have hσ_decomp : σ₂ = (q₀_2 : ℂ) • vecProj u₀ + (q₁_2 : ℂ) • vecProj u₁ := by
        calc σ₂ = S * 1 * S := by rw [Matrix.mul_one, hSS]
          _ = S * (vecProj w₀ + vecProj w₁) * S := by
                change vecProj w₀ + vecProj w₁ = 1 at h1_w; rw [h1_w]
          _ = vecProj (S *ᵥ w₀) + vecProj (S *ᵥ w₁) := by
                rw [Matrix.mul_add, Matrix.add_mul, hS_conj_proj, hS_conj_proj]
          _ = (q₀_2 : ℂ) • vecProj u₀ + (q₁_2 : ℂ) • vecProj u₁ := by rw [hproj₀, hproj₁]
      by_cases hord : γ₁ ≤ γ₀
      · refine ⟨u₀, u₁, γ₀ * q₀_2, γ₁ * q₁_2, q₀_2, q₁_2, hu₀, hu₁,
          mul_nonneg hγ₀_nn (le_of_lt hq₀_pos), mul_nonneg hγ₁_nn (le_of_lt hq₁_pos),
          le_of_lt hq₀_pos, le_of_lt hq₁_pos, ?_, hρ_decomp, hσ_decomp⟩
        nlinarith [mul_pos hq₀_pos hq₁_pos]
      · refine ⟨u₁, u₀, γ₁ * q₁_2, γ₀ * q₀_2, q₁_2, q₀_2, hu₁, hu₀,
          mul_nonneg hγ₁_nn (le_of_lt hq₁_pos), mul_nonneg hγ₀_nn (le_of_lt hq₀_pos),
          le_of_lt hq₁_pos, le_of_lt hq₀_pos, ?_,
          by rw [add_comm]; exact hρ_decomp, by rw [add_comm]; exact hσ_decomp⟩
        nlinarith [mul_pos hq₀_pos hq₁_pos]

/-- Subadditivity `(x + y)^s ≤ x^s + y^s` for `x, y ≥ 0` and `s ∈ (0, 1)`. -/
private lemma rpow_add_le_add_rpow {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (x + y) ^ s ≤ x ^ s + y ^ s := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hs.1.ne']
  · have hsum_pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    have h_ratio : ∀ {z : ℝ}, 0 ≤ z → z ≤ x + y → z / (x + y) ≤ (z / (x + y)) ^ s := by
      intro z hz hle
      by_cases hz0 : z = 0
      · simp [hz0, Real.zero_rpow hs.1.ne']
      · have hpos : 0 < z / (x + y) := div_pos (lt_of_le_of_ne hz (Ne.symm hz0)) hsum_pos
        have hle1 : z / (x + y) ≤ 1 := (div_le_one hsum_pos).mpr hle
        calc z / (x + y) = (z / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (z / (x + y)) ^ s := Real.rpow_le_rpow_of_exponent_ge hpos hle1 (le_of_lt hs.2)
    have h1 := h_ratio hx (by linarith)
    have h2 := h_ratio hy (by linarith)
    have hsum1 : x / (x + y) + y / (x + y) = 1 := by
      rw [← add_div, div_self hsum_pos.ne']
    have hle_one : 1 ≤ (x ^ s + y ^ s) / (x + y) ^ s := by
      rw [Real.div_rpow hx (le_of_lt hsum_pos)] at h1
      rw [Real.div_rpow hy (le_of_lt hsum_pos)] at h2
      rw [add_div]
      linarith
    have hrpow_pos : 0 < (x + y) ^ s := Real.rpow_pos_of_pos hsum_pos s
    have hmul := (le_div_iff₀ hrpow_pos).mp hle_one
    linarith

set_option maxHeartbeats 600000 in
/-- Singular-value power identity: for any square matrix `K : Matrix idx idx ℂ` such that
`Kᴴ * K` is strictly positive definite, `matRpow (K * Kᴴ) t = K * psdRpow (Kᴴ * K) _ (t - 1) * Kᴴ`. -/
private lemma matRpow_mul_conjTranspose_of_posDef {idx : Type*} [Fintype idx] [DecidableEq idx]
    {K : Matrix idx idx ℂ} (hKK : (Kᴴ * K).PosDef) (t : ℝ) :
    matRpow (K * Kᴴ) t = K * psdRpow (Kᴴ * K) hKK.posSemidef (t - 1) * Kᴴ := by
  let hH := hKK.posSemidef.isHermitian
  have hW_mem : (hH.eigenvectorUnitary : Matrix idx idx ℂ) ∈ Matrix.unitaryGroup idx ℂ :=
    hH.eigenvectorUnitary.2
  have hW_mul : (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ) = 1 :=
    Unitary.star_mul_self_of_mem hW_mem
  have hW_mul' : (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hW_mem
  have hspec : Kᴴ * K = (hH.eigenvectorUnitary : Matrix idx idx ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix idx idx ℂ)ᴴ := by
    have h := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h; exact h
  obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hH.eigenvalues := ⟨_, rfl⟩
  have hev_pos : ∀ i, 0 < ev i := by intro i; rw [hev]; exact posDef_eigenvalues_pos hKK i
  obtain ⟨W, hW_eq⟩ : ∃ W : Matrix idx idx ℂ, W = hH.eigenvectorUnitary := ⟨_, rfl⟩
  rw [← hev, ← hW_eq] at hspec; rw [← hW_eq] at hW_mem hW_mul hW_mul'
  have h_ev_cancel : ∀ i : idx, (ev i) ^ (-1 / 2 : ℝ) * ev i * (ev i) ^ (-1 / 2 : ℝ) = 1 := by
    intro i
    calc (ev i) ^ (-1 / 2 : ℝ) * ev i * (ev i) ^ (-1 / 2 : ℝ)
        = (ev i) ^ (-1 / 2 : ℝ) * (ev i) ^ (1 : ℝ) * (ev i) ^ (-1 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = 1 := by
          rw [← Real.rpow_add (hev_pos i), ← Real.rpow_add (hev_pos i)]
          norm_num [Real.rpow_zero]
  have h_ev_t : ∀ i : idx,
      (ev i) ^ (-1 / 2 : ℝ) * (ev i) ^ t * (ev i) ^ (-1 / 2 : ℝ) = (ev i) ^ (t - 1) := by
    intro i
    rw [← Real.rpow_add (hev_pos i), ← Real.rpow_add (hev_pos i)]
    congr 1; ring
  let D_inv_half := diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
  have hD_herm : D_inv_halfᴴ = D_inv_half := by
    ext i j; by_cases hij : i = j <;> simp [D_inv_half, hij, Ne.symm, RCLike.star_def]
  let W' : Matrix idx idx ℂ := K * W * D_inv_half
  have hW'_mem : W' ∈ Matrix.unitaryGroup idx ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change W'ᴴ * W' = 1
    dsimp only [W']
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD_herm]
    have hassoc : (D_inv_half * (Wᴴ * Kᴴ)) * (K * W * D_inv_half) =
        D_inv_half * (Wᴴ * (Kᴴ * K) * W) * D_inv_half := by simp only [Matrix.mul_assoc]
    rw [hassoc, hspec]
    have hmid : Wᴴ * (W * diagonal (fun i => (ev i : ℂ)) * Wᴴ) * W =
        diagonal (fun i => (ev i : ℂ)) := by
      calc Wᴴ * (W * diagonal (fun i => (ev i : ℂ)) * Wᴴ) * W
          = (Wᴴ * W) * diagonal (fun i => (ev i : ℂ)) * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun i => (ev i : ℂ)) := by rw [hW_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hmid]; dsimp only [D_inv_half]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
    exact_mod_cast h_ev_cancel i
  have hKK'_spec : K * Kᴴ = W' * diagonal (fun i => (ev i : ℂ)) * W'ᴴ := by
    dsimp only [W', D_inv_half]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD_herm]
    have hassoc : (K * W * diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) *
        diagonal (fun i => (ev i : ℂ)) *
        (diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) * (Wᴴ * Kᴴ)) =
        K * (W * (diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
          diagonal (fun i => (ev i : ℂ)) *
          diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) * Wᴴ) * Kᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hd1 : diagonal (fun i =>
        (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (ev i : ℂ) *
        (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]
      refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
      exact_mod_cast h_ev_cancel i
    rw [hd1, Matrix.mul_one, hW_mul', Matrix.mul_one]
  rw [matRpow_eq_psdRpow (Matrix.posSemidef_self_mul_conjTranspose K) t,
    psdRpow_eq_of_unitary_diag _ hW'_mem ev hKK'_spec t,
    psdRpow_eq_of_unitary_diag hKK.posSemidef hW_mem ev hspec (t - 1)]
  dsimp only [W', D_inv_half]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD_herm]
  have hassoc : (K * W * diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) *
      diagonal (fun i => ((if 0 < ev i then (ev i) ^ t else 0 : ℝ) : ℂ)) *
      (diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) * (Wᴴ * Kᴴ)) =
      K * (W * (diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
        diagonal (fun i => ((if 0 < ev i then (ev i) ^ t else 0 : ℝ) : ℂ)) *
        diagonal (fun i => (((ev i) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) * Wᴴ) * Kᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2; congr 1; congr 1
  refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
  simp only [hev_pos i, ↓reduceIte]
  exact_mod_cast h_ev_t i

set_option maxHeartbeats 800000 in
/-- **Two-Dimensional Petz Moment Sandwich and Block-PSD Geometric Witness**:
For any rank-one decomposition `ρ₂ = p₁ U + p₂ V`, `σ₂ = q₁ U + q₂ V` (`U = vecProj u`,
`V = vecProj v`, `‖u‖ = ‖v‖ = 1`, `p₁, p₂, q₁, q₂ ≥ 0`, `p₂ q₁ ≤ p₁ q₂`) and any `t ∈ (0, 1)`,
with `W = ‖star u ⬝ᵥ v‖ ^ 2 * p₁ ^ t * q₂ ^ (1 - t)`:
`W ≤ petzMoment ρ₂ σ₂ t ≤ 8 * (p₁ ^ t * q₁ ^ (1 - t) + p₂ ^ t * q₂ ^ (1 - t)) + 4 * W`,
and there exists `E₂ ≥ 0` with `fromBlocks ρ₂ E₂ E₂ σ₂ ≥ 0` and
`E₂.trace.re = √(p₁ q₁) + √(p₂ q₂)`. -/
theorem fin2_rankOne_petz_sandwich {u v : Fin 2 → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    {p₁ p₂ q₁ q₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (hord : p₂ * q₁ ≤ p₁ * q₂) :
    let ρ₂ : Matrix (Fin 2) (Fin 2) ℂ := (p₁ : ℂ) • vecProj u + (p₂ : ℂ) • vecProj v
    let σ₂ : Matrix (Fin 2) (Fin 2) ℂ := (q₁ : ℂ) • vecProj u + (q₂ : ℂ) • vecProj v
    (∃ E₂ : Matrix (Fin 2) (Fin 2) ℂ,
      E₂.PosSemidef ∧
      (Matrix.fromBlocks ρ₂ E₂ E₂ σ₂).PosSemidef ∧
      E₂.trace.re = Real.sqrt (p₁ * q₁) + Real.sqrt (p₂ * q₂)) ∧
    ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      ‖star u ⬝ᵥ v‖ ^ 2 * p₁ ^ t * q₂ ^ (1 - t) ≤ petzMoment ρ₂ σ₂ t ∧
      petzMoment ρ₂ σ₂ t ≤
        8 * (p₁ ^ t * q₁ ^ (1 - t) + p₂ ^ t * q₂ ^ (1 - t)) +
        4 * (‖star u ⬝ᵥ v‖ ^ 2 * p₁ ^ t * q₂ ^ (1 - t)) := by
  intro ρ₂ σ₂
  have hρ_psd : ρ₂.PosSemidef :=
    ((vecProj_posSemidef u).smul (by exact_mod_cast hp₁)).add
      ((vecProj_posSemidef v).smul (by exact_mod_cast hp₂))
  have hσ_psd : σ₂.PosSemidef :=
    ((vecProj_posSemidef u).smul (by exact_mod_cast hq₁)).add
      ((vecProj_posSemidef v).smul (by exact_mod_cast hq₂))
  have hproj_sq : ∀ {w : Fin 2 → ℂ}, star w ⬝ᵥ w = 1 → vecProj w * vecProj w = vecProj w := by
    intro w hw; ext i j
    simp only [Matrix.mul_apply, vecProj_apply]
    calc ∑ k : Fin 2, w i * star (w k) * (w k * star (w j))
        = w i * (∑ k : Fin 2, star (w k) * w k) * star (w j) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = w i * star (w j) := by
          have : (∑ k : Fin 2, star (w k) * w k) = star w ⬝ᵥ w := rfl
          rw [this, hw, mul_one]
  have hproj_tr : ∀ {w : Fin 2 → ℂ}, star w ⬝ᵥ w = 1 → (vecProj w).trace = 1 := by
    intro w hw
    rw [star_dotProduct_self_eq_sum_norm_sq] at hw
    rw [vecProj_trace]
    exact_mod_cast hw
  refine ⟨?_, ?_⟩
  · -- Construct `E₂ = √(p₁ q₁) • vecProj u + √(p₂ q₂) • vecProj v`:
    let E₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      ((Real.sqrt (p₁ * q₁) : ℝ) : ℂ) • vecProj u +
      ((Real.sqrt (p₂ * q₂) : ℝ) : ℂ) • vecProj v
    have hE₂_psd : E₂.PosSemidef :=
      ((vecProj_posSemidef u).smul (by exact_mod_cast Real.sqrt_nonneg _)).add
        ((vecProj_posSemidef v).smul (by exact_mod_cast Real.sqrt_nonneg _))
    have h_one_blk : ∀ {w : Fin 2 → ℂ} (hw : star w ⬝ᵥ w = 1) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q),
        (Matrix.fromBlocks ((p : ℂ) • vecProj w) (((Real.sqrt (p * q) : ℝ) : ℂ) • vecProj w)
          (((Real.sqrt (p * q) : ℝ) : ℂ) • vecProj w) ((q : ℂ) • vecProj w)).PosSemidef := by
      intro w hw p q hp hq
      let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
        Matrix.fromBlocks (((Real.sqrt p : ℝ) : ℂ) • vecProj w) 0
          (((Real.sqrt q : ℝ) : ℂ) • vecProj w) 0
      have hLL : L * Lᴴ =
          Matrix.fromBlocks ((p : ℂ) • vecProj w) (((Real.sqrt (p * q) : ℝ) : ℂ) • vecProj w)
            (((Real.sqrt (p * q) : ℝ) : ℂ) • vecProj w) ((q : ℂ) • vecProj w) := by
        dsimp only [L]
        rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
        simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_smul, (vecProj_isHermitian w).eq,
          RCLike.star_def, Complex.conj_ofReal, Matrix.mul_zero, add_zero,
          Matrix.smul_mul, Matrix.mul_smul, hproj_sq hw, smul_smul]
        have h1 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt hp
        have h2 : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) =
            ((Real.sqrt (p * q) : ℝ) : ℂ) := by
          norm_cast; exact (Real.sqrt_mul hp q).symm
        have h3 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) =
            ((Real.sqrt (p * q) : ℝ) : ℂ) := by rw [mul_comm, h2]
        have h4 : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt hq
        rw [h1, h2, h3, h4]
      rw [← hLL]; exact Matrix.posSemidef_self_mul_conjTranspose L
    have hsum_blk : Matrix.fromBlocks ρ₂ E₂ E₂ σ₂ =
        Matrix.fromBlocks ((p₁ : ℂ) • vecProj u) (((Real.sqrt (p₁ * q₁) : ℝ) : ℂ) • vecProj u)
          (((Real.sqrt (p₁ * q₁) : ℝ) : ℂ) • vecProj u) ((q₁ : ℂ) • vecProj u) +
        Matrix.fromBlocks ((p₂ : ℂ) • vecProj v) (((Real.sqrt (p₂ * q₂) : ℝ) : ℂ) • vecProj v)
          (((Real.sqrt (p₂ * q₂) : ℝ) : ℂ) • vecProj v) ((q₂ : ℂ) • vecProj v) := by
      ext (i | i) (j | j) <;> simp [ρ₂, σ₂, E₂]
    refine ⟨E₂, hE₂_psd, by rw [hsum_blk]; exact (h_one_blk hu hp₁ hq₁).add (h_one_blk hv hp₂ hq₂), ?_⟩
    dsimp only [E₂]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hproj_tr hu, hproj_tr hv,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_re]
  · intro t ht
    have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    -- Scalar reverse cross-term bound from `p₂ * q₁ ≤ p₁ * q₂`:
    have h_rev_cross : p₂ ^ t * q₁ ^ (1 - t) ≤ p₁ ^ t * q₁ ^ (1 - t) + p₂ ^ t * q₂ ^ (1 - t) := by
      have h_or : p₂ ≤ p₁ ∨ q₁ ≤ q₂ := by
        by_contra hnot
        push_neg at hnot
        nlinarith
      rcases h_or with hp_le | hq_le
      · have h1 : p₂ ^ t ≤ p₁ ^ t := Real.rpow_le_rpow hp₂ hp_le (le_of_lt ht.1)
        have h2 : p₂ ^ t * q₁ ^ (1 - t) ≤ p₁ ^ t * q₁ ^ (1 - t) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq₁ _)
        linarith [mul_nonneg (Real.rpow_nonneg hp₂ t) (Real.rpow_nonneg hq₂ (1 - t))]
      · have h1 : q₁ ^ (1 - t) ≤ q₂ ^ (1 - t) := Real.rpow_le_rpow hq₁ hq_le (le_of_lt ht'.1)
        have h2 : p₂ ^ t * q₁ ^ (1 - t) ≤ p₂ ^ t * q₂ ^ (1 - t) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hp₂ _)
        linarith [mul_nonneg (Real.rpow_nonneg hp₁ t) (Real.rpow_nonneg hq₁ (1 - t))]
    constructor
    · -- Lower bound `W(t) ≤ petzMoment ρ₂ σ₂ t`:
      have hρ_ge : LoewnerLE ((p₁ : ℂ) • vecProj u) ρ₂ := by
        rw [LoewnerLE]; dsimp only [ρ₂]; rw [add_sub_cancel_left]
        exact (vecProj_posSemidef v).smul (by exact_mod_cast hp₂)
      have hσ_ge : LoewnerLE ((q₂ : ℂ) • vecProj v) σ₂ := by
        rw [LoewnerLE]; dsimp only [σ₂]; rw [add_sub_cancel_right]
        exact (vecProj_posSemidef u).smul (by exact_mod_cast hq₁)
      have hmon := petzMoment_mono
        ((vecProj_posSemidef u).smul (by exact_mod_cast hp₁)) hρ_psd
        ((vecProj_posSemidef v).smul (by exact_mod_cast hq₂)) hσ_psd
        hρ_ge hσ_ge ht
      rwa [petzMoment_rankOne hu hv hp₁ hq₂ ht] at hmon
    · -- Upper bound split at `‖star u ⬝ᵥ v‖ ≤ 1 / 2` vs `1 / 2 < ‖star u ⬝ᵥ v‖`:
      by_cases hc_le : ‖star u ⬝ᵥ v‖ ≤ 1 / 2
      · -- Case `c ≤ 1 / 2`: prove `(a • U + b • V)^s ≤ 2^{1 - s} • (a^s • U + b^s • V)`:
        have h_pow_ub : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {s : ℝ}
            (hs : s ∈ Set.Ioo (0 : ℝ) 1),
            LoewnerLE (matRpow ((a : ℂ) • vecProj u + (b : ℂ) • vecProj v) s)
              (((2 ^ (1 - s) : ℝ) : ℂ) •
                (((a ^ s : ℝ) : ℂ) • vecProj u + ((b ^ s : ℝ) : ℂ) • vecProj v)) := by
          intro a b ha hb s hs
          have h2s_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 - s) := by
            calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
              _ ≤ (2 : ℝ) ^ (1 - s) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hs.2])
          by_cases ha0 : a = 0
          · subst ha0
            simp only [Complex.ofReal_zero, zero_smul, zero_add, Real.zero_rpow hs.1.ne']
            rw [matRpow_smul_vecProj hv hb hs.1]
            rw [LoewnerLE]
            have hsub : (((2 ^ (1 - s) : ℝ) : ℂ) • (((b ^ s : ℝ) : ℂ) • vecProj v)) -
                (((b ^ s : ℝ) : ℂ) • vecProj v) =
                ((((2 ^ (1 - s) - 1) * b ^ s : ℝ) : ℂ)) • vecProj v := by
              ext i j; simp; ring
            rw [hsub]
            exact (vecProj_posSemidef v).smul
              (by exact_mod_cast mul_nonneg (sub_nonneg.mpr h2s_ge1) (Real.rpow_nonneg hb s))
          · by_cases hb0 : b = 0
            · subst hb0
              simp only [Complex.ofReal_zero, zero_smul, add_zero, Real.zero_rpow hs.1.ne']
              rw [matRpow_smul_vecProj hu ha hs.1]
              rw [LoewnerLE]
              have hsub : (((2 ^ (1 - s) : ℝ) : ℂ) • (((a ^ s : ℝ) : ℂ) • vecProj u)) -
                  (((a ^ s : ℝ) : ℂ) • vecProj u) =
                  ((((2 ^ (1 - s) - 1) * a ^ s : ℝ) : ℂ)) • vecProj u := by
                ext i j; simp; ring
              rw [hsub]
              exact (vecProj_posSemidef u).smul
                (by exact_mod_cast mul_nonneg (sub_nonneg.mpr h2s_ge1) (Real.rpow_nonneg ha s))
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
              let V₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r j => if j = 0 then u r else v r
              let L_half : Matrix (Fin 2) (Fin 2) ℂ :=
                diagonal ![((a ^ (1 / 2 : ℝ) : ℝ) : ℂ), ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ)]
              have hLh_herm : L_halfᴴ = L_half := by
                ext i j; fin_cases i <;> fin_cases j <;> simp [L_half, RCLike.star_def]
              let K : Matrix (Fin 2) (Fin 2) ℂ := V₀ * L_half
              have hKK'_eq : K * Kᴴ = (a : ℂ) • vecProj u + (b : ℂ) • vecProj v := by
                dsimp only [K]
                rw [Matrix.conjTranspose_mul, hLh_herm]
                have hassoc : V₀ * L_half * (L_half * V₀ᴴ) = V₀ * (L_half * L_half) * V₀ᴴ := by
                  simp only [Matrix.mul_assoc]
                rw [hassoc]
                have hLsq : L_half * L_half = diagonal ![(a : ℂ), (b : ℂ)] := by
                  dsimp only [L_half]; rw [Matrix.diagonal_mul_diagonal]
                  refine Matrix.diagonal_eq_diagonal_iff.mpr fun k => ?_
                  fin_cases k
                  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
                    have : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
                      rw [← Real.rpow_add ha_pos]; norm_num [Real.rpow_one]
                    exact_mod_cast this
                  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
                    have : b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) = b := by
                      rw [← Real.rpow_add hb_pos]; norm_num [Real.rpow_one]
                    exact_mod_cast this
                rw [hLsq]
                ext i j
                rw [mul_diagonal_mul_conjTranspose_apply, Fin.sum_univ_two]
                simp [V₀, vecProj_apply]; ring
              -- Gram lower bound `(1 / 2 : ℂ) • 1 ≤ V₀ᴴ * V₀`:
              have hGram_ge : LoewnerLE (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
                  (V₀ᴴ * V₀) := by
                have hHermG : (V₀ᴴ * V₀ - ((1 / 2 : ℝ) : ℂ) • 1).IsHermitian := by
                  refine (Matrix.posSemidef_conjTranspose_mul_self V₀).isHermitian.sub ?_
                  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
                    RCLike.star_def, Complex.conj_ofReal]
                rw [LoewnerLE, Matrix.posSemidef_iff_dotProduct_mulVec]
                refine ⟨hHermG, fun x => ?_⟩
                rw [Complex.le_def]
                refine ⟨?_, (herm_quad_im_zero hHermG x).symm⟩
                have hVx : V₀ *ᵥ x = (x 0) • u + (x 1) • v := by
                  ext r; simp [V₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
                have hquadV : star x ⬝ᵥ ((V₀ᴴ * V₀) *ᵥ x) = star (V₀ *ᵥ x) ⬝ᵥ (V₀ *ᵥ x) := by
                  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
                have hvu_conj : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
                  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply,
                    star_add, star_mul', star_star]; ring
                have hexpV : (star (V₀ *ᵥ x) ⬝ᵥ (V₀ *ᵥ x)).re =
                    ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + 2 * (star (x 0) * (star u ⬝ᵥ v) * x 1).re := by
                  rw [hVx]
                  simp only [star_add, star_smul, add_dotProduct, dotProduct_add,
                    smul_dotProduct, dotProduct_smul, smul_eq_mul, hu, hv, hvu_conj, mul_one]
                  have h0_sq : (x 0 * star (x 0)).re = ‖x 0‖ ^ 2 := by
                    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
                  have h1_sq : (x 1 * star (x 1)).re = ‖x 1‖ ^ 2 := by
                    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
                  have h00 : (star (x 0) * x 0).re = ‖x 0‖ ^ 2 := by rw [mul_comm, h0_sq]
                  have h11 : (star (x 1) * x 1).re = ‖x 1‖ ^ 2 := by rw [mul_comm, h1_sq]
                  have hcross1 : (x 0 * (star (x 1) * star (star u ⬝ᵥ v))).re =
                      (star (x 0) * (star u ⬝ᵥ v) * x 1).re := by
                    have : x 0 * (star (x 1) * star (star u ⬝ᵥ v)) =
                        star (star (x 0) * (star u ⬝ᵥ v) * x 1) := by
                      simp only [star_mul', star_star]; ring
                    rw [this, RCLike.star_def, Complex.conj_re]
                  have hcross2 : (x 1 * (star (x 0) * (star u ⬝ᵥ v))).re =
                      (star (x 0) * (star u ⬝ᵥ v) * x 1).re := by
                    congr 1; ring
                  simp only [Complex.add_re, mul_add, mul_assoc] at *
                  linarith
                have hexp1 : (star x ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ x)).re =
                    (1 / 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
                  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
                    star_dotProduct_self_eq_sum_norm_sq, Fin.sum_univ_two]
                  norm_cast
                have hre_abs : -((1 / 2) * (‖x 0‖ * ‖x 1‖)) ≤
                    (star (x 0) * (star u ⬝ᵥ v) * x 1).re := by
                  have h1 : |(star (x 0) * (star u ⬝ᵥ v) * x 1).re| ≤
                      ‖star (x 0) * (star u ⬝ᵥ v) * x 1‖ := Complex.abs_re_le_norm _
                  rw [norm_mul, norm_mul, norm_star] at h1
                  have h2 : ‖x 0‖ * ‖star u ⬝ᵥ v‖ * ‖x 1‖ ≤ (1 / 2) * (‖x 0‖ * ‖x 1‖) := by
                    calc ‖x 0‖ * ‖star u ⬝ᵥ v‖ * ‖x 1‖ = ‖star u ⬝ᵥ v‖ * (‖x 0‖ * ‖x 1‖) := by ring
                      _ ≤ (1 / 2) * (‖x 0‖ * ‖x 1‖) :=
                        mul_le_mul_of_nonneg_right hc_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  linarith [(abs_le.mp h1).1]
                rw [Matrix.sub_mulVec, dotProduct_sub, hquadV, Complex.sub_re, Complex.zero_re,
                  hexpV, hexp1]
                nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
              let A₀ : Matrix (Fin 2) (Fin 2) ℂ :=
                diagonal ![((a / 2 : ℝ) : ℂ), ((b / 2 : ℝ) : ℂ)]
              have hA₀_le_KK : LoewnerLE A₀ (Kᴴ * K) := by
                have h := loewnerLE_conjTranspose_mul_mul hGram_ge L_half
                have hLHS : L_half * (((1 / 2 : ℝ) : ℂ) • 1) * L_halfᴴ = A₀ := by
                  rw [hLh_herm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
                  dsimp only [L_half, A₀]; rw [Matrix.diagonal_mul_diagonal]
                  ext i j; fin_cases i <;> fin_cases j <;> simp
                  · norm_cast; rw [← Real.rpow_add ha_pos]; norm_num [Real.rpow_one]; ring
                  · norm_cast; rw [← Real.rpow_add hb_pos]; norm_num [Real.rpow_one]; ring
                have hRHS : L_half * (V₀ᴴ * V₀) * L_halfᴴ = Kᴴ * K := by
                  dsimp only [K]; rw [Matrix.conjTranspose_mul, hLh_herm]; simp [Matrix.mul_assoc]
                rwa [hLHS, hRHS] at h
              have hA₀_spec : A₀ =
                  (1 : Matrix (Fin 2) (Fin 2) ℂ) *
                    diagonal (fun k : Fin 2 => (((if k = 0 then a / 2 else b / 2) : ℝ) : ℂ)) *
                    (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
                ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
              have hA₀_pd : A₀.PosDef := by
                rw [Matrix.posDef_iff_dotProduct_mulVec]
                refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, RCLike.star_def],
                  fun x hx => ?_⟩
                have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
                  by_contra hall; push_neg at hall
                  exact hx (by ext k; fin_cases k <;> simp [hall.1, hall.2])
                have hexp : star x ⬝ᵥ (A₀ *ᵥ x) =
                    (((a / 2) * ‖x 0‖ ^ 2 + (b / 2) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
                  simp only [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
                    RCLike.star_def]
                  simp only [Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
                    Matrix.cons_val_zero, Matrix.cons_val_one,
                    zero_mul, add_zero, zero_add]
                  have h0 : (starRingEnd ℂ) (x 0) * (((a / 2 : ℝ) : ℂ) * x 0) =
                      (((a / 2) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
                    calc (starRingEnd ℂ) (x 0) * (((a / 2 : ℝ) : ℂ) * x 0)
                        = ((a / 2 : ℝ) : ℂ) * (x 0 * (starRingEnd ℂ) (x 0)) := by ring
                      _ = (((a / 2) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
                          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
                  have h1 : (starRingEnd ℂ) (x 1) * (((b / 2 : ℝ) : ℂ) * x 1) =
                      (((b / 2) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
                    calc (starRingEnd ℂ) (x 1) * (((b / 2 : ℝ) : ℂ) * x 1)
                        = ((b / 2 : ℝ) : ℂ) * (x 1 * (starRingEnd ℂ) (x 1)) := by ring
                      _ = (((b / 2) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
                          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
                  rw [h0, h1, ← Complex.ofReal_add]
                rw [hexp]
                have hpos_re : 0 < (a / 2) * ‖x 0‖ ^ 2 + (b / 2) * ‖x 1‖ ^ 2 := by
                  rcases hne with h0 | h1
                  · exact add_pos_of_pos_of_nonneg
                      (mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr h0)))
                      (mul_nonneg (by linarith) (sq_nonneg _))
                  · exact add_pos_of_nonneg_of_pos
                      (mul_nonneg (by linarith) (sq_nonneg _))
                      (mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr h1)))
                rw [Complex.lt_def, Complex.zero_re, Complex.zero_im,
                  Complex.ofReal_re, Complex.ofReal_im]
                exact ⟨hpos_re, rfl⟩
              have hKK_pd : (Kᴴ * K).PosDef := by
                have hEq : Kᴴ * K = A₀ + (Kᴴ * K - A₀) := by abel
                rw [hEq]; exact hA₀_pd.add_posSemidef hA₀_le_KK
              have hs' : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
              have hmon_1ms := psdRpow_mono_of_loewnerLE hA₀_pd.posSemidef hKK_pd.posSemidef
                hA₀_le_KK hs'
              have hinv_ant := psdRpow_neg_one_antitone
                ((posDef_psdRpow_props hA₀_pd).1 (1 - s))
                ((posDef_psdRpow_props hKK_pd).1 (1 - s)) hmon_1ms
              have hrpow_inv_eq : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef),
                  psdRpow (psdRpow M hM.posSemidef (1 - s))
                    ((posDef_psdRpow_props hM).1 (1 - s)).posSemidef (-1) =
                  psdRpow M hM.posSemidef (s - 1) := by
                intro M hM
                let Z := psdRpow M hM.posSemidef (1 - s)
                have hZ_pd : Z.PosDef := (posDef_psdRpow_props hM).1 (1 - s)
                let X := psdRpow Z hZ_pd.posSemidef (-1)
                let Y := psdRpow M hM.posSemidef (s - 1)
                have hXZ : X * Z = 1 := by
                  have hZ1 : Z = psdRpow Z hZ_pd.posSemidef 1 := by
                    have := (posDef_psdRpow_props hZ_pd).2.1 (1 / 2) (1 / 2)
                    rw [psdRpow_half_eq_sqrt Z hZ_pd.posSemidef,
                      CFC.sqrt_mul_sqrt_self Z hZ_pd.posSemidef.nonneg] at this
                    norm_num at this; exact this
                  calc X * Z = X * psdRpow Z hZ_pd.posSemidef 1 := by conv_lhs => rhs; rw [hZ1]
                    _ = 1 := by
                        dsimp only [X]; rw [(posDef_psdRpow_props hZ_pd).2.1]
                        norm_num [(posDef_psdRpow_props hZ_pd).2.2]
                have hZY : Z * Y = 1 := by
                  dsimp only [Z, Y]; rw [(posDef_psdRpow_props hM).2.1]
                  have : (1 - s) + (s - 1) = 0 := by ring
                  rw [this, (posDef_psdRpow_props hM).2.2]
                calc X = X * (Z * Y) := by rw [hZY, Matrix.mul_one]
                  _ = (X * Z) * Y := (Matrix.mul_assoc X Z Y).symm
                  _ = Y := by rw [hXZ, Matrix.one_mul]
              rw [hrpow_inv_eq hKK_pd, hrpow_inv_eq hA₀_pd] at hinv_ant
              rw [← hKK'_eq, matRpow_mul_conjTranspose_of_posDef hKK_pd s]
              have hconjK := loewnerLE_conjTranspose_mul_mul hinv_ant K
              have hRHS_eval : K * psdRpow A₀ hA₀_pd.posSemidef (s - 1) * Kᴴ =
                  ((2 ^ (1 - s) : ℝ) : ℂ) •
                    (((a ^ s : ℝ) : ℂ) • vecProj u + ((b ^ s : ℝ) : ℂ) • vecProj v) := by
                rw [psdRpow_eq_of_unitary_diag hA₀_pd.posSemidef (Submonoid.one_mem _)
                  (fun k : Fin 2 => if k = 0 then a / 2 else b / 2) hA₀_spec (s - 1)]
                simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
                dsimp only [K]; rw [Matrix.conjTranspose_mul, hLh_herm]
                have hassoc : (V₀ * L_half) *
                    diagonal (fun i : Fin 2 =>
                      ((if 0 < (if i = 0 then a / 2 else b / 2) then
                        (if i = 0 then a / 2 else b / 2) ^ (s - 1) else 0 : ℝ) : ℂ)) *
                    (L_half * V₀ᴴ) =
                    V₀ * (L_half * diagonal (fun i : Fin 2 =>
                      ((if 0 < (if i = 0 then a / 2 else b / 2) then
                        (if i = 0 then a / 2 else b / 2) ^ (s - 1) else 0 : ℝ) : ℂ)) * L_half) *
                      V₀ᴴ := by
                  simp only [Matrix.mul_assoc]
                rw [hassoc]
                have hmid : L_half * diagonal (fun i : Fin 2 =>
                    ((if 0 < (if i = 0 then a / 2 else b / 2) then
                      (if i = 0 then a / 2 else b / 2) ^ (s - 1) else 0 : ℝ) : ℂ)) * L_half =
                    diagonal ![((2 ^ (1 - s) * a ^ s : ℝ) : ℂ),
                      ((2 ^ (1 - s) * b ^ s : ℝ) : ℂ)] := by
                  dsimp only [L_half]
                  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
                  refine Matrix.diagonal_eq_diagonal_iff.mpr fun k => ?_
                  have hdiv_pow : ∀ {x : ℝ} (hx : 0 < x),
                      x ^ (1 / 2 : ℝ) * (x / 2) ^ (s - 1) * x ^ (1 / 2 : ℝ) =
                      2 ^ (1 - s) * x ^ s := by
                    intro x hx
                    rw [Real.div_rpow (le_of_lt hx) zero_le_two]
                    calc x ^ (1 / 2 : ℝ) * (x ^ (s - 1) / (2 : ℝ) ^ (s - 1)) * x ^ (1 / 2 : ℝ)
                        = ((2 : ℝ) ^ (s - 1))⁻¹ *
                            (x ^ (1 / 2 : ℝ) * x ^ (s - 1) * x ^ (1 / 2 : ℝ)) := by ring
                      _ = 2 ^ (1 - s) * x ^ s := by
                          rw [← Real.rpow_neg zero_le_two,
                            ← Real.rpow_add hx, ← Real.rpow_add hx]
                          congr 1 <;> [congr 1; congr 1] <;> ring
                  fin_cases k
                  · have hpos0 : 0 < a / 2 := half_pos ha_pos
                    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hpos0, Matrix.cons_val_zero]
                    exact_mod_cast hdiv_pow ha_pos
                  · have hpos1 : 0 < b / 2 := half_pos hb_pos
                    simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, hpos1,
                      Matrix.cons_val_one, Matrix.cons_val_zero]
                    exact_mod_cast hdiv_pow hb_pos
                rw [hmid]
                ext i j
                rw [mul_diagonal_mul_conjTranspose_apply, Fin.sum_univ_two]
                simp [V₀, vecProj_apply]; ring
              rwa [hRHS_eval] at hconjK
        have hρ_t := h_pow_ub hp₁ hp₂ ht
        have hσ_1mt := h_pow_ub hq₁ hq₂ ht'
        have h_exp_1mt : 1 - (1 - t) = t := by ring
        rw [h_exp_1mt] at hσ_1mt
        let R_ρ := ((2 ^ (1 - t) : ℝ) : ℂ) •
          (((p₁ ^ t : ℝ) : ℂ) • vecProj u + ((p₂ ^ t : ℝ) : ℂ) • vecProj v)
        let R_σ := ((2 ^ t : ℝ) : ℂ) •
          (((q₁ ^ (1 - t) : ℝ) : ℂ) • vecProj u + ((q₂ ^ (1 - t) : ℝ) : ℂ) • vecProj v)
        have hRσ_psd : R_σ.PosSemidef := by
          dsimp only [R_σ]
          refine Matrix.PosSemidef.smul ?_ (by exact_mod_cast Real.rpow_nonneg zero_le_two t)
          exact ((vecProj_posSemidef u).smul (by exact_mod_cast Real.rpow_nonneg hq₁ _)).add
            ((vecProj_posSemidef v).smul (by exact_mod_cast Real.rpow_nonneg hq₂ _))
        -- `Tr(ρ^t σ^{1-t}) ≤ Tr(ρ^t R_σ) ≤ Tr(R_ρ R_σ)` via square-root conjugation:
        have h_tr_mono : ∀ {X₁ X₂ Y : Matrix (Fin 2) (Fin 2) ℂ},
            LoewnerLE X₁ X₂ → Y.PosSemidef → (X₁ * Y).trace.re ≤ (X₂ * Y).trace.re := by
          intro X₁ X₂ Y hX hY
          let SY := CFC.sqrt Y
          have hSY_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq
          have hSY_sq := CFC.sqrt_mul_sqrt_self Y hY.nonneg
          have hle := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hX SY)
          have hcyc : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, (SY * Z * SYᴴ).trace = (Z * Y).trace := by
            intro Z
            rw [hSY_herm, Matrix.trace_mul_comm (SY * Z) SY, ← Matrix.mul_assoc, hSY_sq,
              Matrix.trace_mul_comm]
          rwa [hcyc, hcyc] at hle
        have h_tr_mono_R : ∀ {X Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ},
            X.PosSemidef → LoewnerLE Y₁ Y₂ → (X * Y₁).trace.re ≤ (X * Y₂).trace.re := by
          intro X Y₁ Y₂ hX hY
          let SX := CFC.sqrt X
          have hSX_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq
          have hSX_sq := CFC.sqrt_mul_sqrt_self X hX.nonneg
          have hle := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hY SX)
          have hcyc : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, (SX * Z * SXᴴ).trace = (X * Z).trace := by
            intro Z; rw [hSX_herm, Matrix.trace_mul_cycle SX Z SX, hSX_sq]
          rwa [hcyc, hcyc] at hle
        have hstep1 : (matRpow ρ₂ t * matRpow σ₂ (1 - t)).trace.re ≤
            (matRpow ρ₂ t * R_σ).trace.re :=
          h_tr_mono_R (matRpow_posSemidef ρ₂ t) hσ_1mt
        have hstep2 : (matRpow ρ₂ t * R_σ).trace.re ≤ (R_ρ * R_σ).trace.re :=
          h_tr_mono hρ_t hRσ_psd
        have hRR_val : (R_ρ * R_σ).trace.re =
            2 * (p₁ ^ t * q₁ ^ (1 - t) + p₂ ^ t * q₂ ^ (1 - t) +
              ‖star u ⬝ᵥ v‖ ^ 2 * p₁ ^ t * q₂ ^ (1 - t) +
              ‖star u ⬝ᵥ v‖ ^ 2 * p₂ ^ t * q₁ ^ (1 - t)) := by
          dsimp only [R_ρ, R_σ]
          have h2prod : ((2 ^ (1 - t) : ℝ) : ℂ) * ((2 ^ t : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
            norm_cast; rw [← Real.rpow_add two_pos]; norm_num
          have hvu_norm : ‖star v ⬝ᵥ u‖ = ‖star u ⬝ᵥ v‖ := by
            have : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
              simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply,
                star_add, star_mul', star_star]; ring
            rw [this, norm_star]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2prod, Matrix.trace_smul,
            Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.trace_add, Matrix.trace_smul,
            vecProj_mul_vecProj_trace, hu, hv, hvu_norm, norm_one, one_pow, smul_eq_mul]
          norm_cast; ring
        have hc_sq_le1 : ‖star u ⬝ᵥ v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (star u ⬝ᵥ v)]
        unfold petzMoment
        have hcomb := le_trans hstep1 hstep2
        rw [hRR_val] at hcomb
        have h_c2_rev : ‖star u ⬝ᵥ v‖ ^ 2 * p₂ ^ t * q₁ ^ (1 - t) ≤
            p₁ ^ t * q₁ ^ (1 - t) + p₂ ^ t * q₂ ^ (1 - t) := by
          have h1 : ‖star u ⬝ᵥ v‖ ^ 2 * (p₂ ^ t * q₁ ^ (1 - t)) ≤ 1 * (p₂ ^ t * q₁ ^ (1 - t)) :=
            mul_le_mul_of_nonneg_right hc_sq_le1
              (mul_nonneg (Real.rpow_nonneg hp₂ t) (Real.rpow_nonneg hq₁ (1 - t)))
          linarith
        nlinarith [mul_nonneg (Real.rpow_nonneg hp₁ t) (Real.rpow_nonneg hq₁ (1 - t)),
          mul_nonneg (Real.rpow_nonneg hp₂ t) (Real.rpow_nonneg hq₂ (1 - t)),
          mul_nonneg (sq_nonneg ‖star u ⬝ᵥ v‖)
            (mul_nonneg (Real.rpow_nonneg hp₁ t) (Real.rpow_nonneg hq₂ (1 - t)))]
      · -- Case `1 / 2 < c`: `4 * c^2 > 1`, apply `petzMoment_le_trace_rpow`:
        have hc_gt : 1 / 2 < ‖star u ⬝ᵥ v‖ := not_le.mp hc_le
        have h4c2 : 1 ≤ 4 * ‖star u ⬝ᵥ v‖ ^ 2 := by nlinarith
        have hholder := petzMoment_le_trace_rpow hρ_psd hσ_psd ht
        have htr_ρ : ρ₂.trace.re = p₁ + p₂ := by
          dsimp only [ρ₂]
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hproj_tr hu, hproj_tr hv]
          simp
        have htr_σ : σ₂.trace.re = q₁ + q₂ := by
          dsimp only [σ₂]
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hproj_tr hu, hproj_tr hv]
          simp
        rw [htr_ρ, htr_σ] at hholder
        have hsub_p := rpow_add_le_add_rpow hp₁ hp₂ ht
        have hsub_q := rpow_add_le_add_rpow hq₁ hq₂ ht'
        have hprod_le : (p₁ + p₂) ^ t * (q₁ + q₂) ^ (1 - t) ≤
            (p₁ ^ t + p₂ ^ t) * (q₁ ^ (1 - t) + q₂ ^ (1 - t)) :=
          mul_le_mul hsub_p hsub_q (Real.rpow_nonneg (add_nonneg hq₁ hq₂) _)
            (add_nonneg (Real.rpow_nonneg hp₁ _) (Real.rpow_nonneg hp₂ _))
        have hW_ge : p₁ ^ t * q₂ ^ (1 - t) ≤ 4 * (‖star u ⬝ᵥ v‖ ^ 2 * p₁ ^ t * q₂ ^ (1 - t)) := by
          have hnn := mul_nonneg (Real.rpow_nonneg hp₁ t) (Real.rpow_nonneg hq₂ (1 - t))
          nlinarith
        nlinarith [mul_nonneg (Real.rpow_nonneg hp₁ t) (Real.rpow_nonneg hq₁ (1 - t)),
          mul_nonneg (Real.rpow_nonneg hp₂ t) (Real.rpow_nonneg hq₂ (1 - t))]

/-- Entrywise application of any `CPTPMap` preserves `2 × 2` block positive semidefiniteness. -/
lemma cptp_fromBlocks_posSemidef {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (Ψ : CPTPMap idx₁ idx₂) {X E Y : Matrix idx₁ idx₁ ℂ}
    (hB : (Matrix.fromBlocks X E E Y).PosSemidef) :
    (Matrix.fromBlocks (Ψ.apply X) (Ψ.apply E) (Ψ.apply E) (Ψ.apply Y)).PosSemidef := by
  have hEq : Matrix.fromBlocks (Ψ.apply X) (Ψ.apply E) (Ψ.apply E) (Ψ.apply Y) =
      ∑ r : Fin Ψ.krausLen,
        (Matrix.fromBlocks (Ψ.kraus r) 0 0 (Ψ.kraus r)) *
          Matrix.fromBlocks X E E Y *
          (Matrix.fromBlocks (Ψ.kraus r) 0 0 (Ψ.kraus r))ᴴ := by
    have hterm : ∀ r : Fin Ψ.krausLen,
        (Matrix.fromBlocks (Ψ.kraus r) 0 0 (Ψ.kraus r)) *
          Matrix.fromBlocks X E E Y *
          (Matrix.fromBlocks (Ψ.kraus r) 0 0 (Ψ.kraus r))ᴴ =
        Matrix.fromBlocks (Ψ.kraus r * X * (Ψ.kraus r)ᴴ) (Ψ.kraus r * E * (Ψ.kraus r)ᴴ)
          (Ψ.kraus r * E * (Ψ.kraus r)ᴴ) (Ψ.kraus r * Y * (Ψ.kraus r)ᴴ) := by
      intro r
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    simp_rw [hterm]
    ext (i | i) (j | j) <;> simp [CPTPMap.apply, CPMap.apply, Matrix.sum_apply]
  rw [hEq]
  exact Matrix.posSemidef_sum Finset.univ fun r _ => hB.mul_mul_conjTranspose_same _

/-! ## 5. Explicit `R = 2^100` Faithful 3D Experiments and Rate Upper Bound `< 0.82` -/

/-- Base scale parameter `R = 2^100` for the explicit three-dimensional separation pair. -/
def sepBaseR : ℝ := (2 : ℝ) ^ (100 : ℕ)

lemma sepBaseR_pos : 0 < sepBaseR := by
  unfold sepBaseR; positivity

lemma sepBaseR_gt_one : 1 < sepBaseR := by
  unfold sepBaseR; norm_num

lemma sepBaseR_rpow_eq_two_rpow (x : ℝ) :
    sepBaseR ^ x = (2 : ℝ) ^ (100 * x) := by
  unfold sepBaseR
  rw [← Real.rpow_natCast 2 100, ← Real.rpow_mul zero_le_two]
  norm_num

lemma sepBaseR_ge_three : (3 : ℝ) ≤ sepBaseR := by
  unfold sepBaseR; norm_num

lemma sepBaseR_ge_six : (6 : ℝ) ≤ sepBaseR := by
  unfold sepBaseR; norm_num

attribute [irreducible] sepBaseR

/-- Unit vector `b(a, h) = (R^{-a/2}, R^{-h/2}, √(1 - R^{-a} - R^{-h})) ∈ ℂ^3`. -/
def sepUnitVec (a h : ℝ) : Fin 3 → ℂ :=
  ![((sepBaseR ^ (-a / 2) : ℝ) : ℂ),
    ((sepBaseR ^ (-h / 2) : ℝ) : ℂ),
    ((Real.sqrt (1 - sepBaseR ^ (-a) - sepBaseR ^ (-h)) : ℝ) : ℂ)]

/-- Explicit `3 × 3` real-entry unitary matrix whose columns `(v₀, v₁, v₂)` form an orthonormal
basis of `ℂ^3` with first column `v₀ = sepUnitVec a h` (valid whenever `R^{-a} + R^{-h} < 1`). -/
def sepUnitVecUnitary (a h : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let β₀ : ℝ := sepBaseR ^ (-a / 2)
  let β₁ : ℝ := sepBaseR ^ (-h / 2)
  let β₂ : ℝ := Real.sqrt (1 - sepBaseR ^ (-a) - sepBaseR ^ (-h))
  let r : ℝ := Real.sqrt (sepBaseR ^ (-a) + sepBaseR ^ (-h))
  ![![(β₀ : ℂ), ((-β₁ / r : ℝ) : ℂ), ((-β₀ * β₂ / r : ℝ) : ℂ)],
    ![(β₁ : ℂ), ((β₀ / r : ℝ) : ℂ), ((-β₁ * β₂ / r : ℝ) : ℂ)],
    ![(β₂ : ℂ), 0, (r : ℂ)]]

lemma sepUnitVec_and_unitary_props {a h : ℝ}
    (hsum_lt1 : sepBaseR ^ (-a) + sepBaseR ^ (-h) < 1) :
    star (sepUnitVec a h) ⬝ᵥ sepUnitVec a h = 1 ∧
    sepUnitVecUnitary a h ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    (∀ i : Fin 3, sepUnitVecUnitary a h i 0 = sepUnitVec a h i) ∧
    vecProj (sepUnitVec a h) =
      sepUnitVecUnitary a h * diagonal ![(1 : ℂ), 0, 0] * (sepUnitVecUnitary a h)ᴴ := by
  have hRa_pos : 0 < sepBaseR ^ (-a) := Real.rpow_pos_of_pos sepBaseR_pos _
  have hRh_pos : 0 < sepBaseR ^ (-h) := Real.rpow_pos_of_pos sepBaseR_pos _
  let β₀ : ℝ := sepBaseR ^ (-a / 2)
  let β₁ : ℝ := sepBaseR ^ (-h / 2)
  let β₂ : ℝ := Real.sqrt (1 - sepBaseR ^ (-a) - sepBaseR ^ (-h))
  let r : ℝ := Real.sqrt (sepBaseR ^ (-a) + sepBaseR ^ (-h))
  have hβ₀_sq : β₀ ^ 2 = sepBaseR ^ (-a) := by
    dsimp only [β₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    congr 1; norm_num
  have hβ₁_sq : β₁ ^ 2 = sepBaseR ^ (-h) := by
    dsimp only [β₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    congr 1; norm_num
  have hβ₂_sq : β₂ ^ 2 = 1 - sepBaseR ^ (-a) - sepBaseR ^ (-h) :=
    Real.sq_sqrt (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (add_pos hRa_pos hRh_pos)
  have hr_sq : r ^ 2 = sepBaseR ^ (-a) + sepBaseR ^ (-h) :=
    Real.sq_sqrt (le_of_lt (add_pos hRa_pos hRh_pos))
  have hnorm1 : star (sepUnitVec a h) ⬝ᵥ sepUnitVec a h = 1 := by
    simp only [sepUnitVec, dotProduct, Fin.sum_univ_three, Pi.star_apply, RCLike.star_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Complex.conj_ofReal]
    norm_cast
    change β₀ * β₀ + β₁ * β₁ + β₂ * β₂ = 1
    nlinarith [hβ₀_sq, hβ₁_sq, hβ₂_sq]
  have hU_mem : sepUnitVecUnitary a h ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    let U0 : Matrix (Fin 3) (Fin 3) ℂ :=
      ![![(β₀ : ℂ), ((-β₁ / r : ℝ) : ℂ), ((-β₀ * β₂ / r : ℝ) : ℂ)],
        ![(β₁ : ℂ), ((β₀ / r : ℝ) : ℂ), ((-β₁ * β₂ / r : ℝ) : ℂ)],
        ![(β₂ : ℂ), 0, (r : ℂ)]]
    have hU_def : sepUnitVecUnitary a h = U0 := rfl
    rw [hU_def, Matrix.mem_unitaryGroup_iff']
    change U0ᴴ * U0 = 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [U0, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, RCLike.star_def, Complex.conj_ofReal,
        map_zero, zero_mul, mul_zero, add_zero]
    · norm_cast; nlinarith [hβ₀_sq, hβ₁_sq, hβ₂_sq]
    · norm_cast; ring
    · norm_cast; field_simp [hr_pos.ne']; rw [hβ₀_sq, hβ₁_sq, hr_sq]; ring
    · norm_cast; ring
    · norm_cast; field_simp [hr_pos.ne']; rw [hβ₀_sq, hβ₁_sq, hr_sq]; ring
    · norm_cast; ring
    · norm_cast; field_simp [hr_pos.ne']; rw [hβ₀_sq, hβ₁_sq, hr_sq]; ring
    · norm_cast; ring
    · norm_cast
      field_simp [hr_pos.ne']
      have hr4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [hr4, hβ₀_sq, hβ₁_sq, hβ₂_sq, hr_sq]
      ring
  have hcol0 : ∀ i : Fin 3, sepUnitVecUnitary a h i 0 = sepUnitVec a h i := by
    intro i; fin_cases i <;> rfl
  have hproj : vecProj (sepUnitVec a h) =
      sepUnitVecUnitary a h * diagonal ![(1 : ℂ), 0, 0] * (sepUnitVecUnitary a h)ᴴ := by
    ext i j
    rw [mul_diagonal_mul_conjTranspose_apply, Fin.sum_univ_three]
    simp [hcol0, vecProj_apply]
  exact ⟨hnorm1, hU_mem, hcol0, hproj⟩

/-- Diagonal three-level state `diag(1 - R^{-L} - R^{-k}, R^{-L}, R^{-k})`. -/
def sepDiagState (L k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal
    ![((1 - sepBaseR ^ (-L) - sepBaseR ^ (-k) : ℝ) : ℂ),
      ((sepBaseR ^ (-L) : ℝ) : ℂ),
      ((sepBaseR ^ (-k) : ℝ) : ℂ)]

/-- Tilted full-rank three-level state `(1 - R^{-k}) |b(a,h)⟩⟨b(a,h)| + (R^{-k} / 3) I_3`. -/
def sepTiltedState (a h k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 - sepBaseR ^ (-k) : ℝ) : ℂ) • vecProj (sepUnitVec a h) +
  ((sepBaseR ^ (-k) / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

lemma sepDiagState_isFaithfulState {L k : ℝ}
    (hsum : sepBaseR ^ (-L) + sepBaseR ^ (-k) < 1) :
    IsFaithfulState (sepDiagState L k) := by
  have hL_pos : 0 < sepBaseR ^ (-L) := Real.rpow_pos_of_pos sepBaseR_pos _
  have hk_pos : 0 < sepBaseR ^ (-k) := Real.rpow_pos_of_pos sepBaseR_pos _
  let d : Fin 3 → ℝ := ![1 - sepBaseR ^ (-L) - sepBaseR ^ (-k), sepBaseR ^ (-L), sepBaseR ^ (-k)]
  have hd_pos : ∀ i : Fin 3, 0 < d i := by
    intro i; fin_cases i <;> simp only [d, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> linarith
  have hEq : sepDiagState L k = diagonal (fun i => (d i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sepDiagState, d]
  refine ⟨?_, ?_⟩
  · rw [hEq]
    have hpsd : (diagonal (fun i => (d i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast le_of_lt (hd_pos i)
    rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hpsd]
    have hinv : diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * diagonal (fun i => (d i : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
      norm_cast; exact inv_mul_cancel₀ (hd_pos i).ne'
    intro u v huv
    have h := congr_arg (diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))).mulVec huv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
    exact h
  · simp only [sepDiagState, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_cast; ring

lemma sepTiltedState_spectral_and_faithful {a h k : ℝ}
    (hsum : sepBaseR ^ (-a) + sepBaseR ^ (-h) < 1) (hk : 0 < k) :
    sepTiltedState a h k =
      sepUnitVecUnitary a h *
        diagonal ![((1 - (2 / 3) * sepBaseR ^ (-k) : ℝ) : ℂ),
          ((sepBaseR ^ (-k) / 3 : ℝ) : ℂ),
          ((sepBaseR ^ (-k) / 3 : ℝ) : ℂ)] *
        (sepUnitVecUnitary a h)ᴴ ∧
    IsFaithfulState (sepTiltedState a h k) := by
  obtain ⟨hnorm, hU_mem, _, hproj⟩ := sepUnitVec_and_unitary_props hsum
  have hU_mul : (sepUnitVecUnitary a h)ᴴ * sepUnitVecUnitary a h = 1 :=
    Unitary.star_mul_self_of_mem hU_mem
  have hU_mul' : sepUnitVecUnitary a h * (sepUnitVecUnitary a h)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hU_mem
  have hk_lt1 : sepBaseR ^ (-k) < 1 := by
    calc sepBaseR ^ (-k) < sepBaseR ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt sepBaseR_gt_one (by linarith)
      _ = 1 := Real.rpow_zero _
  have hk_pos : 0 < sepBaseR ^ (-k) := Real.rpow_pos_of_pos sepBaseR_pos _
  have hspec : sepTiltedState a h k =
      sepUnitVecUnitary a h *
        diagonal ![((1 - (2 / 3) * sepBaseR ^ (-k) : ℝ) : ℂ),
          ((sepBaseR ^ (-k) / 3 : ℝ) : ℂ),
          ((sepBaseR ^ (-k) / 3 : ℝ) : ℂ)] *
        (sepUnitVecUnitary a h)ᴴ := by
    unfold sepTiltedState
    have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        sepUnitVecUnitary a h * diagonal ![(1 : ℂ), 1, 1] * (sepUnitVecUnitary a h)ᴴ := by
      have hd1 : diagonal ![(1 : ℂ), 1, 1] = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd1, Matrix.mul_one, hU_mul']
    conv_lhs => rw [hproj, hone]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨hspec, ?_, ?_⟩
  · let d : Fin 3 → ℝ :=
      ![1 - (2 / 3) * sepBaseR ^ (-k), sepBaseR ^ (-k) / 3, sepBaseR ^ (-k) / 3]
    have hd_pos : ∀ i : Fin 3, 0 < d i := by
      intro i; fin_cases i <;> simp only [d, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;> linarith
    have hspec' : sepTiltedState a h k =
        sepUnitVecUnitary a h * diagonal (fun i => (d i : ℂ)) * (sepUnitVecUnitary a h)ᴴ := by
      rw [hspec]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [d]
    have hpsd : (sepTiltedState a h k).PosSemidef := by
      rw [hspec']
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
      rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast le_of_lt (hd_pos i)
    rw [Matrix.PosSemidef.posDef_iff_mulVec_injective hpsd]
    let M_inv := sepUnitVecUnitary a h * diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) *
      (sepUnitVecUnitary a h)ᴴ
    have hinv : M_inv * sepTiltedState a h k = 1 := by
      dsimp only [M_inv]; rw [hspec']
      have hassoc : (sepUnitVecUnitary a h * diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) *
          (sepUnitVecUnitary a h)ᴴ) *
          (sepUnitVecUnitary a h * diagonal (fun i => (d i : ℂ)) * (sepUnitVecUnitary a h)ᴴ) =
          sepUnitVecUnitary a h *
            (diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * diagonal (fun i => (d i : ℂ))) *
            (sepUnitVecUnitary a h)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (sepUnitVecUnitary a h)ᴴ (sepUnitVecUnitary a h), hU_mul,
          Matrix.one_mul]
      rw [hassoc, Matrix.diagonal_mul_diagonal]
      have hd1 : diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ) * (d i : ℂ)) = 1 := by
        rw [← Matrix.diagonal_one]; refine Matrix.diagonal_eq_diagonal_iff.mpr fun i => ?_
        norm_cast; exact inv_mul_cancel₀ (hd_pos i).ne'
      rw [hd1, Matrix.mul_one, hU_mul']
    intro u v huv
    have h' := congr_arg M_inv.mulVec huv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
      Matrix.one_mulVec] at h'
    exact h'
  · unfold sepTiltedState
    have htr_proj : (vecProj (sepUnitVec a h)).trace = 1 := by
      rw [star_dotProduct_self_eq_sum_norm_sq] at hnorm
      rw [vecProj_trace]; exact_mod_cast hnorm
    have htr_one : (1 : Matrix (Fin 3) (Fin 3) ℂ).trace = 3 := by
      simp [Matrix.trace]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr_proj, htr_one,
      smul_eq_mul, smul_eq_mul]
    push_cast; ring

private lemma sep_neg_exp_lt_quarter {x : ℝ} (hx : 1 / 5 ≤ x) :
    sepBaseR ^ (-x) ≤ 1 / 4 := by
  calc sepBaseR ^ (-x) ≤ sepBaseR ^ (-(1 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by linarith)
    _ = (2 : ℝ) ^ (-20 : ℝ) := by rw [sepBaseR_rpow_eq_two_rpow]; norm_num
    _ ≤ (2 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 1 / 4 := by norm_num

lemma sepSourceX_state0_faithful : IsFaithfulState (sepDiagState 50 (10 ^ 6)) := by
  refine sepDiagState_isFaithfulState ?_
  have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 50)
  have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 10 ^ 6)
  exact lt_of_le_of_lt (add_le_add h1 h2) (by norm_num)

lemma sepSourceX_state1_faithful : IsFaithfulState (sepTiltedState 3 1 (10 ^ 6)) := by
  refine (sepTiltedState_spectral_and_faithful ?_ (by norm_num)).2
  have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 3)
  have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 1)
  linarith

lemma sepTargetY_state0_faithful : IsFaithfulState (sepDiagState 4 1000) := by
  refine sepDiagState_isFaithfulState ?_
  have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 4)
  have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 1000)
  linarith

lemma sepTargetY_state1_faithful : IsFaithfulState (sepTiltedState (5 / 2) (4 / 5) 1000) := by
  refine (sepTiltedState_spectral_and_faithful ?_ (by norm_num)).2
  have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 5 / 2)
  have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 4 / 5)
  linarith

/-- Explicit faithful three-dimensional source experiment `X = (A, B)` with parameters
`(L, a, h, k) = (50, 3, 1, 10^6)` at base `R = 2^100`. -/
def sepSourceX : BinaryExperiment (Fin 3) where
  state0 := sepDiagState 50 (10 ^ 6)
  state1 := sepTiltedState 3 1 (10 ^ 6)
  h0 := sepSourceX_state0_faithful.isQuantumState
  h1 := sepSourceX_state1_faithful.isQuantumState

/-- Explicit faithful three-dimensional target experiment `Y = (C, D)` with parameters
`(L, a, h, k) = (4, 5/2, 4/5, 1000)` at base `R = 2^100`. -/
def sepTargetY : BinaryExperiment (Fin 3) where
  state0 := sepDiagState 4 1000
  state1 := sepTiltedState (5 / 2) (4 / 5) 1000
  h0 := sepTargetY_state0_faithful.isQuantumState
  h1 := sepTargetY_state1_faithful.isQuantumState

/-- Tensor-power covariance of `rawGeomMean` for positive semidefinite matrices. -/
lemma rawGeomMean_tensorPowerMat {idx : Type*} [Fintype idx] [DecidableEq idx]
    {X Y : Matrix idx idx ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) (m : ℕ) :
    rawGeomMean (tensorPowerMat X m) (tensorPowerMat Y m) =
      tensorPowerMat (rawGeomMean X Y) m := by
  have hmat_pow : ∀ {M : Matrix idx idx ℂ} (hM : M.PosSemidef) (p : ℝ),
      matRpow (tensorPowerMat M m) p = tensorPowerMat (matRpow M p) m := by
    intro M hM p
    rw [matRpow_eq_psdRpow (tensorPowerMat_posSemidef hM m) p,
      matRpow_eq_psdRpow hM p, psdRpow_tensorPowerMat M hM m p]
  have hinner_psd : (matRpow Y (-1 / 2) * X * matRpow Y (-1 / 2)).PosSemidef := by
    have hEq : matRpow Y (-1 / 2) * X * matRpow Y (-1 / 2) =
        matRpow Y (-1 / 2) * X * (matRpow Y (-1 / 2))ᴴ := by
      rw [(matRpow_isHermitian Y (-1 / 2)).eq]
    rw [hEq]; exact hX.mul_mul_conjTranspose_same _
  unfold rawGeomMean
  rw [hmat_pow hY (1 / 2), hmat_pow hY (-1 / 2), tensorPowerMat_mul, tensorPowerMat_mul,
    hmat_pow hinner_psd (1 / 2), tensorPowerMat_mul, tensorPowerMat_mul]

/-- Any quantum state `ρ` (`ρ.PosSemidef`, `ρ.trace = 1`) satisfies `(star u ⬝ᵥ (ρ *ᵥ u)).re ≤ 1`
for every unit vector `u` (`star u ⬝ᵥ u = 1`). -/
private lemma quantumState_quad_le_one {idx : Type*} [Fintype idx] [DecidableEq idx]
    {ρ : Matrix idx idx ℂ} (hρ : IsQuantumState ρ) {u : idx → ℂ} (hu : star u ⬝ᵥ u = 1) :
    (star u ⬝ᵥ (ρ *ᵥ u)).re ≤ 1 := by
  let V : Matrix idx (Fin 1) ℂ := Matrix.of fun i _ => u i
  have hV : Vᴴ * V = 1 := by
    ext a b; fin_cases a; fin_cases b
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct] using hu
  let P : Matrix idx idx ℂ := 1 - V * Vᴴ
  have hP_herm : Pᴴ = P := by
    dsimp only [P]; simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hP_sq : P * P = P := by
    dsimp only [P]
    calc (1 - V * Vᴴ) * (1 - V * Vᴴ)
        = 1 - V * Vᴴ - V * Vᴴ + (V * Vᴴ) * (V * Vᴴ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          abel
      _ = 1 - V * Vᴴ := by
          have hVV : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
            calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
              _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
          rw [hVV]; abel
  have htr_eq : ρ.trace = (Vᴴ * ρ * V).trace + (P * ρ * Pᴴ).trace := by
    rw [Matrix.trace_mul_cycle Vᴴ ρ V, Matrix.trace_mul_cycle P ρ Pᴴ, hP_herm, hP_sq]
    dsimp only [P]
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.trace_add, add_sub_cancel]
  have hP_nn : 0 ≤ (P * ρ * Pᴴ).trace.re :=
    posSemidef_trace_re_nonneg (hρ.1.mul_mul_conjTranspose_same P)
  have hV_val : (Vᴴ * ρ * V).trace = star u ⬝ᵥ (ρ *ᵥ u) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_unique, V, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum, Pi.star_apply, RCLike.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hre := congr_arg Complex.re htr_eq
  rw [hρ.2, Complex.one_re, Complex.add_re, hV_val] at hre
  linarith

private lemma block_posSemidef_mulVec_norm_le
    {C D E : Matrix (Fin 3) (Fin 3) ℂ} {η : ℝ}
    (hC : IsQuantumState C) (hD : IsQuantumState D)
    (hE_herm : E.IsHermitian)
    (hBE : (Matrix.fromBlocks C E E D).PosSemidef)
    (hη_pos : 0 < η) {v : Fin 3 → ℂ}
    (hv_cases : (star v ⬝ᵥ (C *ᵥ v)).re ≤ η ∨ (star v ⬝ᵥ (D *ᵥ v)).re ≤ η) :
    Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v) i‖ ^ 2) ≤ Real.sqrt η := by
  let nEv := Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v) i‖ ^ 2)
  change nEv ≤ Real.sqrt η
  by_cases hn0 : nEv = 0
  · rw [hn0]; exact Real.sqrt_nonneg η
  · have hn_nn : 0 ≤ nEv := Real.sqrt_nonneg _
    have hn_pos : 0 < nEv := lt_of_le_of_ne hn_nn (Ne.symm hn0)
    let u : Fin 3 → ℂ := ((1 / nEv : ℝ) : ℂ) • (E *ᵥ v)
    have hu_unit : star u ⬝ᵥ u = 1 := by
      have h1n_nn : 0 ≤ 1 / nEv := le_of_lt (one_div_pos.mpr hn_pos)
      dsimp only [u]
      rw [star_dotProduct_self_eq_sum_norm_sq]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1n_nn, mul_pow, ← Finset.mul_sum]
      norm_cast
      have hsq : ∑ i : Fin 3, ‖(E *ᵥ v) i‖ ^ 2 = nEv ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)).symm
      rw [hsq, _root_.one_div_pow, one_div_mul_cancel (pow_ne_zero 2 hn_pos.ne')]
    have huEv : (star u ⬝ᵥ (E *ᵥ v)).re = nEv := by
      dsimp only [u]
      rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal,
        star_dotProduct_self_eq_sum_norm_sq, smul_eq_mul]
      have hsq : ∑ i : Fin 3, ‖(E *ᵥ v) i‖ ^ 2 = nEv ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)).symm
      rw [hsq]; norm_cast
      field_simp [hn_pos.ne']
    let α : ℝ := η ^ (1 / 4 : ℝ)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hη_pos _
    have hα_sq : α ^ 2 = Real.sqrt η := by
      dsimp only [α]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hη_pos)]
      norm_num
    have hη_div : η / (α ^ 2) = Real.sqrt η := by
      rw [hα_sq, Real.sqrt_eq_rpow, ← Real.rpow_one_sub' (le_of_lt hη_pos) (by norm_num)]
      norm_num
    have hblock_quad : ∀ (x y : Fin 3 → ℂ),
        2 * (star x ⬝ᵥ (E *ᵥ y)).re ≤
          (star x ⬝ᵥ (C *ᵥ x)).re + (star y ⬝ᵥ (D *ᵥ y)).re := by
      intro x y
      let w : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim x (-y)
      have hw := hBE.re_dotProduct_nonneg w
      have hmul_w : Matrix.fromBlocks C E E D *ᵥ w =
          Sum.elim (C *ᵥ x - E *ᵥ y) (E *ᵥ x - D *ᵥ y) := by
        ext (i | i) <;>
          simp [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg,
            Finset.sum_neg_distrib]
      have hsymE : (star y ⬝ᵥ (E *ᵥ x)).re = (star x ⬝ᵥ (E *ᵥ y)).re := by
        rw [herm_dotProduct_mulVec_symm hE_herm y x, RCLike.star_def,
          Complex.conj_re]
      change 0 ≤ (star w ⬝ᵥ (Matrix.fromBlocks C E E D *ᵥ w)).re at hw
      rw [hmul_w] at hw
      have hdot : star w ⬝ᵥ Sum.elim (C *ᵥ x - E *ᵥ y) (E *ᵥ x - D *ᵥ y) =
          star x ⬝ᵥ (C *ᵥ x) - star x ⬝ᵥ (E *ᵥ y) - star y ⬝ᵥ (E *ᵥ x) + star y ⬝ᵥ (D *ᵥ y) := by
        simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.star_apply, Pi.neg_apply, Pi.sub_apply, star_neg, neg_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        ring
      rw [hdot] at hw
      simp only [Complex.add_re, Complex.sub_re, hsymE] at hw
      linarith
    rcases hv_cases with hCv | hDv
    · have hq := hblock_quad (((1 / α : ℝ) : ℂ) • v) ((α : ℂ) • u)
      have h1 : (star (((1 / α : ℝ) : ℂ) • v) ⬝ᵥ (E *ᵥ ((α : ℂ) • u))).re = nEv := by
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hc : ((1 / α : ℝ) : ℂ) * (α : ℂ) = 1 := by
          norm_cast; exact one_div_mul_cancel hα_pos.ne'
        rw [hc, one_mul, herm_dotProduct_mulVec_symm hE_herm v u,
          RCLike.star_def, Complex.conj_re, huEv]
      have h2 : (star (((1 / α : ℝ) : ℂ) • v) ⬝ᵥ (C *ᵥ (((1 / α : ℝ) : ℂ) • v))).re ≤
          Real.sqrt η := by
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hc : ((1 / α : ℝ) : ℂ) * ((1 / α : ℝ) : ℂ) = ((1 / (α ^ 2) : ℝ) : ℂ) := by
          norm_cast; ring
        rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        calc (1 / (α ^ 2)) * (star v ⬝ᵥ (C *ᵥ v)).re ≤ (1 / (α ^ 2)) * η :=
              mul_le_mul_of_nonneg_left hCv (by positivity)
          _ = Real.sqrt η := by rw [one_div_mul_eq_div, hη_div]
      have h3 : (star ((α : ℂ) • u) ⬝ᵥ (D *ᵥ ((α : ℂ) • u))).re ≤ Real.sqrt η := by
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hc : (α : ℂ) * (α : ℂ) = ((α ^ 2 : ℝ) : ℂ) := by norm_cast; ring
        rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hDu := quantumState_quad_le_one hD hu_unit
        calc (α ^ 2) * (star u ⬝ᵥ (D *ᵥ u)).re ≤ (α ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hDu (by positivity)
          _ = Real.sqrt η := by rw [mul_one, hα_sq]
      linarith
    · have hq := hblock_quad ((α : ℂ) • u) (((1 / α : ℝ) : ℂ) • v)
      have h1 : (star ((α : ℂ) • u) ⬝ᵥ (E *ᵥ (((1 / α : ℝ) : ℂ) • v))).re = nEv := by
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hc : (α : ℂ) * ((1 / α : ℝ) : ℂ) = 1 := by
          norm_cast; exact mul_one_div_cancel hα_pos.ne'
        rw [hc, one_mul, huEv]
      have h2 : (star ((α : ℂ) • u) ⬝ᵥ (C *ᵥ ((α : ℂ) • u))).re ≤ Real.sqrt η := by
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hc : (α : ℂ) * (α : ℂ) = ((α ^ 2 : ℝ) : ℂ) := by norm_cast; ring
        rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hCu := quantumState_quad_le_one hC hu_unit
        calc (α ^ 2) * (star u ⬝ᵥ (C *ᵥ u)).re ≤ (α ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left hCu (by positivity)
          _ = Real.sqrt η := by rw [mul_one, hα_sq]
      have h3 : (star (((1 / α : ℝ) : ℂ) • v) ⬝ᵥ (D *ᵥ (((1 / α : ℝ) : ℂ) • v))).re ≤
          Real.sqrt η := by
        rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc]
        have hc : ((1 / α : ℝ) : ℂ) * ((1 / α : ℝ) : ℂ) = ((1 / (α ^ 2) : ℝ) : ℂ) := by
          norm_cast; ring
        rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        calc (1 / (α ^ 2)) * (star v ⬝ᵥ (D *ᵥ v)).re ≤ (1 / (α ^ 2)) * η :=
              mul_le_mul_of_nonneg_left hDv (by positivity)
          _ = Real.sqrt η := by rw [one_div_mul_eq_div, hη_div]
      linarith

set_option maxHeartbeats 600000 in
/-- `3 × 3` geometric mean trace bound `(rawGeomMean C D).trace.re ≤ 6 * R^{-500}` for
`sepTargetY = (C, D)`, yielding `F.trace.re ≤ (6 * R^{-500}) ^ m` for every `F ≥ 0` with
`(fromBlocks (C^{\otimes m}) F F (D^{\otimes m})).PosSemidef`. -/
lemma sepTargetY_block_trace_ub {m : ℕ} {F : Matrix (Fin m → Fin 3) (Fin m → Fin 3) ℂ}
    (hF : F.PosSemidef)
    (hB : (Matrix.fromBlocks (tensorPowerMat sepTargetY.state0 m) F F
      (tensorPowerMat sepTargetY.state1 m)).PosSemidef) :
    F.trace.re ≤ (6 * sepBaseR ^ (-500 : ℝ)) ^ m := by
  let C := sepTargetY.state0
  let D := sepTargetY.state1
  have hC_pd : C.PosDef := sepTargetY_state0_faithful.1
  have hD_pd : D.PosDef := sepTargetY_state1_faithful.1
  -- Reduce `m` copies to `m = 1` via `rawGeomMean_posDef_and_block` and `rawGeomMean_tensorPowerMat`:
  obtain ⟨_, _, hmax_m⟩ :=
    rawGeomMean_posDef_and_block (tensorPowerMat_posDef hC_pd m) (tensorPowerMat_posDef hD_pd m)
  have hF_le := hmax_m hF hB
  rw [rawGeomMean_tensorPowerMat hC_pd.posSemidef hD_pd.posSemidef m] at hF_le
  have htr_le := loewnerLE_trace_re hF_le
  let E := rawGeomMean C D
  obtain ⟨hE_pd, hBE, _⟩ := rawGeomMean_posDef_and_block hC_pd hD_pd
  have hE_im : E.trace.im = 0 := posSemidef_trace_im_zero hE_pd.posSemidef
  have hE_pow_tr : (tensorPowerMat E m).trace.re = (E.trace.re) ^ m := by
    have hE_eq : E.trace = (E.trace.re : ℂ) := by apply Complex.ext <;> simp [hE_im]
    rw [tensorPowerMat_trace, hE_eq]
    norm_cast
  rw [hE_pow_tr] at htr_le
  refine le_trans htr_le (pow_le_pow_left₀ (posSemidef_trace_re_nonneg hE_pd.posSemidef) ?_ m)
  -- Now prove `E.trace.re ≤ 6 * sepBaseR ^ (-500 : ℝ)` on `Fin 3`:
  let η : ℝ := sepBaseR ^ (-1000 : ℝ)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos sepBaseR_pos _
  have hsqrt_η : Real.sqrt η = sepBaseR ^ (-500 : ℝ) := by
    dsimp only [η]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    norm_num
  rw [← hsqrt_η]
  have h_vec_norm : ∀ {v : Fin 3 → ℂ},
      ((star v ⬝ᵥ (C *ᵥ v)).re ≤ η ∨ (star v ⬝ᵥ (D *ᵥ v)).re ≤ η) →
      Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v) i‖ ^ 2) ≤ Real.sqrt η :=
    fun hv => block_posSemidef_mulVec_norm_le sepTargetY.h0 sepTargetY.h1
      hE_pd.posSemidef.isHermitian hBE hη_pos hv
  -- Apply `h_vec_norm` to `e₂ = ![0, 0, 1]` and to columns `v₁, v₂` of `sepUnitVecUnitary (5/2) (4/5)`:
  have hsum_Y : sepBaseR ^ (-(5 / 2 : ℝ)) + sepBaseR ^ (-(4 / 5 : ℝ)) < 1 := by
    have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 5 / 2)
    have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 4 / 5)
    linarith
  obtain ⟨hb_norm, hU_mem, hcol0, _⟩ := sepUnitVec_and_unitary_props hsum_Y
  let U := sepUnitVecUnitary (5 / 2) (4 / 5)
  have hU_mul : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  obtain ⟨hD_spec, _⟩ := sepTiltedState_spectral_and_faithful hsum_Y (by norm_num : (0 : ℝ) < 1000)
  let v₀ : Fin 3 → ℂ := fun i => U i 0
  let v₁ : Fin 3 → ℂ := fun i => U i 1
  let v₂ : Fin 3 → ℂ := fun i => U i 2
  let e₂ : Fin 3 → ℂ := ![0, 0, 1]
  -- 1. `star e₂ ⬝ᵥ (C *ᵥ e₂) = η`:
  have he₂_C : (star e₂ ⬝ᵥ (C *ᵥ e₂)).re ≤ η := by
    have : star e₂ ⬝ᵥ (C *ᵥ e₂) = (η : ℂ) := by
      simp [C, sepTargetY, sepDiagState, e₂, η, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [this, Complex.ofReal_re]
  have hn_e₂ := h_vec_norm (Or.inl he₂_C)
  -- 2. For `k ∈ {1, 2}`, `star v_k ⬝ᵥ (D *ᵥ v_k) = η / 3 ≤ η`:
  have hv_D : ∀ k : Fin 3, k ≠ 0 → (star (fun i => U i k) ⬝ᵥ (D *ᵥ (fun i => U i k))).re ≤ η := by
    intro k hk
    have hU_col : Uᴴ *ᵥ (fun i => U i k) = Pi.single k 1 := by
      ext j
      have h := congr_fun (congr_fun hU_mul j) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
        eq_comm] using h
    have hval : star (fun i => U i k) ⬝ᵥ (D *ᵥ (fun i => U i k)) = ((η / 3 : ℝ) : ℂ) := by
      change star (fun i => U i k) ⬝ᵥ (sepTiltedState (5 / 2) (4 / 5) 1000 *ᵥ (fun i => U i k)) = _
      rw [hD_spec]
      change star (fun i => U i k) ⬝ᵥ
        ((U * diagonal ![((1 - (2 / 3) * η : ℝ) : ℂ), ((η / 3 : ℝ) : ℂ), ((η / 3 : ℝ) : ℂ)] *
          Uᴴ) *ᵥ (fun i => U i k)) = _
      have hstar_col : (star fun i => U i k) ᵥ* U = star (Uᴴ *ᵥ fun i => U i k) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.mul_assoc U, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_col,
        Matrix.dotProduct_mulVec, hstar_col, hU_col]
      fin_cases k
      · exact False.elim (hk rfl)
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [hval, Complex.ofReal_re]
    linarith
  have hn_v₁ := h_vec_norm (Or.inr (hv_D 1 (by decide)))
  have hn_v₂ := h_vec_norm (Or.inr (hv_D 2 (by decide)))
  -- 3. Express `E.trace = (Uᴴ * E * U).trace = ∑_{k=0}^2 star (col k) ⬝ᵥ (E *ᵥ col k)`:
  have htr_U : E.trace =
      star v₀ ⬝ᵥ (E *ᵥ v₀) + star v₁ ⬝ᵥ (E *ᵥ v₁) + star v₂ ⬝ᵥ (E *ᵥ v₂) := by
    have hU_mul' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU_mem
    have hcyc : (Uᴴ * E * U).trace = E.trace := by
      rw [Matrix.trace_mul_cycle Uᴴ E U, hU_mul', Matrix.one_mul]
    rw [← hcyc]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply, v₀, v₁, v₂]
    ring
  -- Cauchy-Schwarz `(star w ⬝ᵥ (E *ᵥ w)).re ≤ √(∑ ‖(E *ᵥ w) i‖^2)` for unit `w`:
  have h_quad_le_norm : ∀ {w : Fin 3 → ℂ},
      (∑ i : Fin 3, ‖w i‖ ^ 2) = 1 →
      (star w ⬝ᵥ (E *ᵥ w)).re ≤ Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ w) i‖ ^ 2) := by
    intro w hw
    have h1 : (star w ⬝ᵥ (E *ᵥ w)).re ≤ ∑ i : Fin 3, ‖w i‖ * ‖(E *ᵥ w) i‖ := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (star (w i) * (E *ᵥ w) i).re ≤ ‖star (w i) * (E *ᵥ w) i‖ := Complex.re_le_norm _
        _ = ‖w i‖ * ‖(E *ᵥ w) i‖ := by rw [norm_mul, norm_star]
    -- `2 a b ≤ (1 / s) a^2 + s b^2` or Cauchy-Schwarz `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)`:
    have hcs : (∑ i : Fin 3, ‖w i‖ * ‖(E *ᵥ w) i‖) ^ 2 ≤
        (∑ i : Fin 3, ‖w i‖ ^ 2) * (∑ i : Fin 3, ‖(E *ᵥ w) i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) (fun i => ‖(E *ᵥ w) i‖)
    rw [hw, one_mul] at hcs
    have hsum_nn : 0 ≤ ∑ i : Fin 3, ‖w i‖ * ‖(E *ᵥ w) i‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h2 : ∑ i : Fin 3, ‖w i‖ * ‖(E *ᵥ w) i‖ ≤ Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ w) i‖ ^ 2) := by
      rw [← Real.sqrt_sq hsum_nn]
      exact Real.sqrt_le_sqrt hcs
    exact le_trans h1 h2
  have hv_norm1 : ∀ k : Fin 3, (∑ i : Fin 3, ‖U i k‖ ^ 2) = 1 := by
    intro k
    have h := congr_fun (congr_fun hU_mul k) k
    have hdot : star (fun i => U i k) ⬝ᵥ (fun i => U i k) = 1 := by
      simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    rw [star_dotProduct_self_eq_sum_norm_sq] at hdot
    exact_mod_cast hdot
  -- 4. Relate `e₂ = β₂ • v₀ + r • v₂` to bound `‖E *ᵥ v₀‖ ≤ 4 √η`:
  let β₂ : ℝ := Real.sqrt (1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)))
  let r : ℝ := Real.sqrt (sepBaseR ^ (-(5 / 2 : ℝ)) + sepBaseR ^ (-(4 / 5 : ℝ)))
  have hβ₂_ge_half : 1 / 2 ≤ β₂ := by
    dsimp only [β₂]
    have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 5 / 2)
    have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 4 / 5)
    have hsqrt_quarter : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
    rw [hsqrt_quarter]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_of_lt hsum_Y)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr
    (add_pos (Real.rpow_pos_of_pos sepBaseR_pos _) (Real.rpow_pos_of_pos sepBaseR_pos _))
  have he₂_rel : (β₂ : ℂ) • v₀ = e₂ - (r : ℂ) • v₂ := by
    have hβ₂_sq : β₂ ^ 2 = 1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)) :=
      Real.sq_sqrt (by linarith)
    have hr_sq : r ^ 2 = sepBaseR ^ (-(5 / 2 : ℝ)) + sepBaseR ^ (-(4 / 5 : ℝ)) :=
      Real.sq_sqrt (le_of_lt (add_pos (Real.rpow_pos_of_pos sepBaseR_pos _)
        (Real.rpow_pos_of_pos sepBaseR_pos _)))
    have hβ₂_def : Real.sqrt (1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ))) = β₂ := rfl
    have hr_def : Real.sqrt (sepBaseR ^ (-(5 / 2 : ℝ)) + sepBaseR ^ (-(4 / 5 : ℝ))) = r := rfl
    ext i
    fin_cases i <;>
      simp only [v₀, v₂, e₂, U, sepUnitVecUnitary, sepUnitVec, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, hβ₂_def, hr_def]
    · norm_cast
      field_simp [hr_pos.ne']; ring
    · norm_cast
      field_simp [hr_pos.ne']; ring
    · norm_cast
      change β₂ * β₂ = 1 - r * r
      nlinarith [hβ₂_sq, hr_sq]
  have hEv₀_rel : (β₂ : ℂ) • (E *ᵥ v₀) = E *ᵥ e₂ - (r : ℂ) • (E *ᵥ v₂) := by
    rw [← Matrix.mulVec_smul, he₂_rel, Matrix.mulVec_sub, Matrix.mulVec_smul]
  -- Triangle inequality on `Fin 3` `ℓ_2` norm: `β₂ * ‖E v₀‖ ≤ ‖E e₂‖ + r * ‖E v₂‖`:
  have hβ₂_pos : 0 < β₂ := lt_of_lt_of_le (by norm_num) hβ₂_ge_half
  have hn_v₀ : Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v₀) i‖ ^ 2) ≤ 4 * Real.sqrt η := by
    have htri : (∑ i : Fin 3, ‖((β₂ : ℂ) • (E *ᵥ v₀)) i‖ ^ 2) ≤
        (Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ e₂) i‖ ^ 2) +
          r * Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v₂) i‖ ^ 2)) ^ 2 := by
      rw [hEv₀_rel]
      have h_each : ∀ i : Fin 3,
          ‖(E *ᵥ e₂ - (r : ℂ) • (E *ᵥ v₂)) i‖ ^ 2 ≤
          ‖(E *ᵥ e₂) i‖ ^ 2 + 2 * r * (‖(E *ᵥ e₂) i‖ * ‖(E *ᵥ v₂) i‖) +
            r ^ 2 * ‖(E *ᵥ v₂) i‖ ^ 2 := by
        intro i
        have h1 : ‖(E *ᵥ e₂) i - (r : ℂ) * (E *ᵥ v₂) i‖ ≤
            ‖(E *ᵥ e₂) i‖ + r * ‖(E *ᵥ v₂) i‖ := by
          calc ‖(E *ᵥ e₂) i - (r : ℂ) * (E *ᵥ v₂) i‖
              ≤ ‖(E *ᵥ e₂) i‖ + ‖(r : ℂ) * (E *ᵥ v₂) i‖ := norm_sub_le _ _
            _ = ‖(E *ᵥ e₂) i‖ + r * ‖(E *ᵥ v₂) i‖ := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
        have hnn_L : 0 ≤ ‖(E *ᵥ e₂) i - (r : ℂ) * (E *ᵥ v₂) i‖ := norm_nonneg _
        have hsq_le : ‖(E *ᵥ e₂) i - (r : ℂ) * (E *ᵥ v₂) i‖ ^ 2 ≤
            (‖(E *ᵥ e₂) i‖ + r * ‖(E *ᵥ v₂) i‖) ^ 2 := by nlinarith
        simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
          (le_trans hsq_le (by ring_nf; exact le_rfl))
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_each i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin 3 => ‖(E *ᵥ e₂) i‖) (fun i : Fin 3 => ‖(E *ᵥ v₂) i‖)
      have hcs_sqrt : ∑ i : Fin 3, ‖(E *ᵥ e₂) i‖ * ‖(E *ᵥ v₂) i‖ ≤
          Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ e₂) i‖ ^ 2) *
          Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v₂) i‖ ^ 2) := by
        have hnn : 0 ≤ ∑ i : Fin 3, ‖(E *ᵥ e₂) i‖ * ‖(E *ᵥ v₂) i‖ :=
          Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        exact Real.sqrt_le_sqrt hcs
      have hA_sq := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖(E *ᵥ e₂) i‖)
      have hB_sq := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖(E *ᵥ v₂) i‖)
      nlinarith
    have hLHS : ∑ i : Fin 3, ‖((β₂ : ℂ) • (E *ᵥ v₀)) i‖ ^ 2 =
        β₂ ^ 2 * ∑ i : Fin 3, ‖(E *ᵥ v₀) i‖ ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hβ₂_pos), mul_pow, ← Finset.mul_sum]
    rw [hLHS] at htri
    have hsqrt_le := Real.sqrt_le_sqrt htri
    rw [Real.sqrt_mul (sq_nonneg β₂), Real.sqrt_sq (le_of_lt hβ₂_pos),
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (le_of_lt hr_pos) (Real.sqrt_nonneg _)))] at hsqrt_le
    have hr_bound : r * Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v₂) i‖ ^ 2) ≤ 1 * Real.sqrt η :=
      mul_le_mul hr_le1 hn_v₂ (Real.sqrt_nonneg _) zero_le_one
    have h2sqrt : β₂ * Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v₀) i‖ ^ 2) ≤ 2 * Real.sqrt η := by
      linarith
    have hhalf_le : (1 / 2) * Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v₀) i‖ ^ 2) ≤
        β₂ * Real.sqrt (∑ i : Fin 3, ‖(E *ᵥ v₀) i‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hβ₂_ge_half (Real.sqrt_nonneg _)
    linarith
  have h0_le := le_trans (h_quad_le_norm (hv_norm1 0)) hn_v₀
  have h1_le := le_trans (h_quad_le_norm (hv_norm1 1)) hn_v₁
  have h2_le := le_trans (h_quad_le_norm (hv_norm1 2)) hn_v₂
  have hre := congr_arg Complex.re htr_U
  simp only [Complex.add_re] at hre
  linarith

/-- Three-point Petz moment bounds for `(sepSourceX, sepTargetY)`:
1. `P_X(1/200) ≥ R^{-5/4} / 4`;
2. `P_X(199/200) ≥ R^{-3} / 4`;
3. `P_Y(21/50) ≤ 4 * R^{-62/25}`. -/
lemma sepSourceX_petz_t0_lb :
    sepBaseR ^ (-5 / 4 : ℝ) / 4 ≤
      petzMoment sepSourceX.state0 sepSourceX.state1 (1 / 200) := by
  let e₁ : Fin 3 → ℂ := ![0, 1, 0]
  have he₁ : star e₁ ⬝ᵥ e₁ = 1 := by simp [e₁, dotProduct, Fin.sum_univ_three]
  have hsum_X : sepBaseR ^ (-3 : ℝ) + sepBaseR ^ (-1 : ℝ) < 1 := by
    have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 3)
    have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 1)
    linarith
  obtain ⟨hb_norm, _, _, _⟩ := sepUnitVec_and_unitary_props hsum_X
  obtain ⟨kX, hkX⟩ : ∃ x : ℝ, x = 10 ^ 6 := ⟨_, rfl⟩
  have hkX_le : sepBaseR ^ (-kX) ≤ 1 / 4 :=
    sep_neg_exp_lt_quarter (by rw [hkX]; norm_num)
  have hkX_nn : 0 ≤ sepBaseR ^ (-kX) := Real.rpow_nonneg (le_of_lt sepBaseR_pos) (-kX)
  have h50_le : sepBaseR ^ (-50 : ℝ) ≤ 1 / 4 :=
    sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 50)
  have h50_nn : 0 ≤ sepBaseR ^ (-50 : ℝ) := Real.rpow_nonneg (le_of_lt sepBaseR_pos) (-50 : ℝ)
  have hA_ge : LoewnerLE (((sepBaseR ^ (-50 : ℝ) : ℝ) : ℂ) • vecProj e₁) sepSourceX.state0 := by
    have hdiff_eq : sepSourceX.state0 - ((sepBaseR ^ (-50 : ℝ) : ℝ) : ℂ) • vecProj e₁ =
        diagonal ![((1 - sepBaseR ^ (-50 : ℝ) - sepBaseR ^ (-kX) : ℝ) : ℂ),
          0, ((sepBaseR ^ (-kX) : ℝ) : ℂ)] := by
      change sepDiagState 50 (10 ^ 6) - ((sepBaseR ^ (-50 : ℝ) : ℝ) : ℂ) • vecProj e₁ = _
      rw [← hkX]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [sepDiagState, e₁, vecProj_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, star_zero, star_one, smul_eq_mul,
          mul_zero, mul_one, sub_zero, sub_self]
    rw [LoewnerLE, hdiff_eq, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · have h0 : (0 : ℝ) ≤ 1 - sepBaseR ^ (-50 : ℝ) - sepBaseR ^ (-kX) := by
        linarith [h50_le, hkX_le]
      exact_mod_cast h0
    · exact le_rfl
    · exact_mod_cast hkX_nn
  have hB_ge : LoewnerLE (((1 - sepBaseR ^ (-kX) : ℝ) : ℂ) • vecProj (sepUnitVec 3 1))
      sepSourceX.state1 := by
    rw [LoewnerLE]
    have hsub : sepSourceX.state1 -
        ((1 - sepBaseR ^ (-kX) : ℝ) : ℂ) • vecProj (sepUnitVec 3 1) =
        ((sepBaseR ^ (-kX) / 3 : ℝ) : ℂ) • 1 := by
      change sepTiltedState 3 1 (10 ^ 6) - _ = _
      rw [← hkX]
      unfold sepTiltedState; abel
    rw [hsub]
    have hdiv_nn : (0 : ℝ) ≤ sepBaseR ^ (-kX) / 3 := div_nonneg hkX_nn (by norm_num)
    exact Matrix.PosSemidef.one.smul (by exact_mod_cast hdiv_nn)
  have hq_ge : 3 / 4 ≤ 1 - sepBaseR ^ (-kX) := by linarith [hkX_le]
  have hq_nn : 0 ≤ 1 - sepBaseR ^ (-kX) := by linarith [hq_ge]
  have ht₀ : (1 / 200 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmon := petzMoment_mono
    ((vecProj_posSemidef e₁).smul (by exact_mod_cast h50_nn))
    sepSourceX.h0.1
    ((vecProj_posSemidef _).smul (by exact_mod_cast hq_nn))
    sepSourceX.h1.1
    hA_ge hB_ge ht₀
  rw [petzMoment_rankOne he₁ hb_norm h50_nn hq_nn ht₀] at hmon
  have hoverlap : ‖star e₁ ⬝ᵥ sepUnitVec 3 1‖ ^ 2 = sepBaseR ^ (-1 : ℝ) := by
    have hdot : star e₁ ⬝ᵥ sepUnitVec 3 1 = ((sepBaseR ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
      simp [e₁, sepUnitVec, dotProduct, Fin.sum_univ_three]
    rw [hdot, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    norm_num
  have hp_pow : (sepBaseR ^ (-50 : ℝ)) ^ (1 / 200 : ℝ) = sepBaseR ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_mul (le_of_lt sepBaseR_pos)]; norm_num
  have hq_pow : 1 / 4 ≤ (1 - sepBaseR ^ (-kX)) ^ (1 - (1 / 200 : ℝ)) := by
    calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 4 : ℝ) ^ (1 - (1 / 200 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (1 - sepBaseR ^ (-kX)) ^ (1 - (1 / 200 : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) (by linarith [hq_ge]) (by norm_num)
  rw [hoverlap, hp_pow] at hmon
  have hprod : sepBaseR ^ (-1 : ℝ) * sepBaseR ^ (-1 / 4 : ℝ) = sepBaseR ^ (-5 / 4 : ℝ) := by
    rw [← Real.rpow_add sepBaseR_pos]; norm_num
  rw [hprod] at hmon
  have hle : sepBaseR ^ (-5 / 4 : ℝ) * (1 / 4) ≤
      sepBaseR ^ (-5 / 4 : ℝ) * (1 - sepBaseR ^ (-kX)) ^ (1 - (1 / 200 : ℝ)) :=
    mul_le_mul_of_nonneg_left hq_pow (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)
  linarith

lemma sepSourceX_petz_t1_lb :
    sepBaseR ^ (-3 : ℝ) / 4 ≤
      petzMoment sepSourceX.state0 sepSourceX.state1 (199 / 200) := by
  let e₀ : Fin 3 → ℂ := ![1, 0, 0]
  have he₀ : star e₀ ⬝ᵥ e₀ = 1 := by simp [e₀, dotProduct, Fin.sum_univ_three]
  have hsum_X : sepBaseR ^ (-3 : ℝ) + sepBaseR ^ (-1 : ℝ) < 1 := by
    have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 3)
    have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 1)
    linarith
  obtain ⟨hb_norm, _, _, _⟩ := sepUnitVec_and_unitary_props hsum_X
  let kX : ℝ := 10 ^ 6
  have hkX_le : sepBaseR ^ (-kX) ≤ 1 / 4 :=
    sep_neg_exp_lt_quarter (by dsimp only [kX]; norm_num)
  have hkX_nn : 0 ≤ sepBaseR ^ (-kX) := Real.rpow_nonneg (le_of_lt sepBaseR_pos) (-kX)
  have h50_le : sepBaseR ^ (-50 : ℝ) ≤ 1 / 4 :=
    sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 50)
  have h50_nn : 0 ≤ sepBaseR ^ (-50 : ℝ) := Real.rpow_nonneg (le_of_lt sepBaseR_pos) (-50 : ℝ)
  have hA_ge : LoewnerLE (((1 / 4 : ℝ) : ℂ) • vecProj e₀) sepSourceX.state0 := by
    have hdiff_eq : sepSourceX.state0 - ((1 / 4 : ℝ) : ℂ) • vecProj e₀ =
        diagonal ![((3 / 4 - sepBaseR ^ (-50 : ℝ) - sepBaseR ^ (-kX) : ℝ) : ℂ),
          ((sepBaseR ^ (-50 : ℝ) : ℝ) : ℂ), ((sepBaseR ^ (-kX) : ℝ) : ℂ)] := by
      change sepDiagState 50 kX - ((1 / 4 : ℝ) : ℂ) • vecProj e₀ = _
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [sepDiagState, e₀, vecProj_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, RCLike.star_def, star_zero, star_one, smul_eq_mul,
          mul_zero, zero_mul, mul_one, sub_zero]
      push_cast; ring
    rw [LoewnerLE, hdiff_eq, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · have h0 : (0 : ℝ) ≤ 3 / 4 - sepBaseR ^ (-50 : ℝ) - sepBaseR ^ (-kX) := by
        have := add_le_add h50_le hkX_le
        linarith
      exact_mod_cast h0
    · exact_mod_cast h50_nn
    · exact_mod_cast hkX_nn
  have hB_ge : LoewnerLE (((1 / 4 : ℝ) : ℂ) • vecProj (sepUnitVec 3 1)) sepSourceX.state1 := by
    rw [LoewnerLE]
    have hsub : sepSourceX.state1 - ((1 / 4 : ℝ) : ℂ) • vecProj (sepUnitVec 3 1) =
        ((3 / 4 - sepBaseR ^ (-kX) : ℝ) : ℂ) • vecProj (sepUnitVec 3 1) +
        ((sepBaseR ^ (-kX) / 3 : ℝ) : ℂ) • 1 := by
      change sepTiltedState 3 1 kX - _ = _
      unfold sepTiltedState
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hsub]
    have h34_nn : (0 : ℝ) ≤ 3 / 4 - sepBaseR ^ (-kX) := by linarith [hkX_le]
    have hdiv_nn : (0 : ℝ) ≤ sepBaseR ^ (-kX) / 3 := div_nonneg hkX_nn (by norm_num)
    exact ((vecProj_posSemidef _).smul (by exact_mod_cast h34_nn)).add
      (Matrix.PosSemidef.one.smul (by exact_mod_cast hdiv_nn))
  have ht₁ : (199 / 200 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmon := petzMoment_mono
    ((vecProj_posSemidef e₀).smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 4)))
    sepSourceX.h0.1
    ((vecProj_posSemidef _).smul (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 4)))
    sepSourceX.h1.1
    hA_ge hB_ge ht₁
  rw [petzMoment_rankOne he₀ hb_norm (by norm_num) (by norm_num) ht₁] at hmon
  have hoverlap : ‖star e₀ ⬝ᵥ sepUnitVec 3 1‖ ^ 2 = sepBaseR ^ (-3 : ℝ) := by
    have hdot : star e₀ ⬝ᵥ sepUnitVec 3 1 = ((sepBaseR ^ (-3 / 2 : ℝ) : ℝ) : ℂ) := by
      simp [e₀, sepUnitVec, dotProduct, Fin.sum_univ_three]
    rw [hdot, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    norm_num
  have hq_cancel : (1 / 4 : ℝ) ^ (199 / 200 : ℝ) * (1 / 4 : ℝ) ^ (1 - (199 / 200 : ℝ)) = 1 / 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
  rw [hoverlap, mul_assoc, hq_cancel] at hmon
  linarith

set_option maxHeartbeats 600000 in
lemma sepTargetY_petz_tstar_ub :
    petzMoment sepTargetY.state0 sepTargetY.state1 (21 / 50) ≤
      4 * sepBaseR ^ (-62 / 25 : ℝ) := by
  have hsum_Y : sepBaseR ^ (-(5 / 2 : ℝ)) + sepBaseR ^ (-(4 / 5 : ℝ)) < 1 := by
    have h1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 5 / 2)
    have h2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 4 / 5)
    linarith
  obtain ⟨_, hU_mem, _, hproj⟩ := sepUnitVec_and_unitary_props hsum_Y
  have hU_mul' : sepUnitVecUnitary (5 / 2) (4 / 5) * (sepUnitVecUnitary (5 / 2) (4 / 5))ᴴ = 1 :=
    Unitary.mul_star_self_of_mem hU_mem
  obtain ⟨hD_spec, _⟩ := sepTiltedState_spectral_and_faithful hsum_Y (by norm_num : (0 : ℝ) < 1000)
  -- Upper bound `matRpow C (21/50) ≤ diagonal ![1, R^{-42/25}, R^{-420}]`:
  let C_ub : Matrix (Fin 3) (Fin 3) ℂ :=
    diagonal ![(1 : ℂ), ((sepBaseR ^ (-42 / 25 : ℝ) : ℝ) : ℂ),
      ((sepBaseR ^ (-420 : ℝ) : ℝ) : ℂ)]
  have hC_rpow_le : LoewnerLE (matRpow sepTargetY.state0 (21 / 50)) C_ub := by
    let dC : Fin 3 → ℝ :=
      ![1 - sepBaseR ^ (-4 : ℝ) - sepBaseR ^ (-1000 : ℝ),
        sepBaseR ^ (-4 : ℝ), sepBaseR ^ (-1000 : ℝ)]
    have hC_spec : sepTargetY.state0 =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) * diagonal (fun i => (dC i : ℂ)) *
          (1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [sepTargetY, sepDiagState, dC, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.mul_one, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [matRpow_eq_psdRpow sepTargetY.h0.1 (21 / 50),
      psdRpow_eq_of_unitary_diag sepTargetY.h0.1 (Submonoid.one_mem _) dC hC_spec (21 / 50)]
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hdiff_diag : C_ub -
        diagonal (fun i => ((if 0 < dC i then (dC i) ^ (21 / 50 : ℝ) else 0 : ℝ) : ℂ)) =
        diagonal (fun i =>
          ((((if i = 0 then (1 : ℝ) else if i = 1 then sepBaseR ^ (-42 / 25 : ℝ)
            else sepBaseR ^ (-420 : ℝ)) -
            (if 0 < dC i then (dC i) ^ (21 / 50 : ℝ) else 0) : ℝ) : ℂ))) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [C_ub, Matrix.sub_apply, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          sub_zero, Complex.ofReal_sub, Complex.ofReal_one]
    rw [LoewnerLE, hdiff_diag, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i
    · have hq1 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 4)
      have hq2 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 1000)
      have hp0 : 0 < 1 - sepBaseR ^ (-4 : ℝ) - sepBaseR ^ (-1000 : ℝ) := by linarith
      have hd0_le1 : 1 - sepBaseR ^ (-4 : ℝ) - sepBaseR ^ (-1000 : ℝ) ≤ 1 := by
        have h1 := Real.rpow_pos_of_pos sepBaseR_pos (-4 : ℝ)
        have h2 := Real.rpow_pos_of_pos sepBaseR_pos (-1000 : ℝ)
        linarith
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, dC, Matrix.cons_val_zero, hp0]
      have hrp : (1 - sepBaseR ^ (-4 : ℝ) - sepBaseR ^ (-1000 : ℝ)) ^ (21 / 50 : ℝ) ≤ 1 :=
        Real.rpow_le_one (le_of_lt hp0) hd0_le1 (by norm_num)
      exact_mod_cast sub_nonneg.mpr hrp
    · have hp1 : 0 < sepBaseR ^ (-4 : ℝ) := Real.rpow_pos_of_pos sepBaseR_pos _
      simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, dC, Matrix.cons_val_one,
        Matrix.cons_val_zero, hp1]
      have heq : (sepBaseR ^ (-4 : ℝ)) ^ (21 / 50 : ℝ) = sepBaseR ^ (-42 / 25 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt sepBaseR_pos)]; norm_num
      rw [heq, sub_self]; exact le_rfl
    · have hp2 : 0 < sepBaseR ^ (-1000 : ℝ) := Real.rpow_pos_of_pos sepBaseR_pos _
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, dC, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hp2]
      have heq : (sepBaseR ^ (-1000 : ℝ)) ^ (21 / 50 : ℝ) = sepBaseR ^ (-420 : ℝ) := by
        rw [← Real.rpow_mul (le_of_lt sepBaseR_pos)]; norm_num
      rw [heq, sub_self]; exact le_rfl
  -- Upper bound `matRpow D (29/50) ≤ vecProj b_Y + R^{-580} • 1`:
  let εD : ℝ := sepBaseR ^ (-580 : ℝ)
  have hεD_nn : 0 ≤ εD := Real.rpow_nonneg (le_of_lt sepBaseR_pos) (-580 : ℝ)
  let D_ub : Matrix (Fin 3) (Fin 3) ℂ :=
    vecProj (sepUnitVec (5 / 2) (4 / 5)) + (εD : ℂ) • 1
  have hD_rpow_le : LoewnerLE (matRpow sepTargetY.state1 (1 - (21 / 50))) D_ub := by
    let U := sepUnitVecUnitary (5 / 2) (4 / 5)
    let η : ℝ := sepBaseR ^ (-1000 : ℝ)
    let dD : Fin 3 → ℝ := ![1 - (2 / 3) * η, η / 3, η / 3]
    have hD_sp : sepTargetY.state1 = U * diagonal (fun i => (dD i : ℂ)) * Uᴴ := by
      change sepTiltedState (5 / 2) (4 / 5) 1000 = _
      rw [hD_spec]; congr 2; ext i j; fin_cases i <;> fin_cases j <;>
        simp only [dD, η, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [matRpow_eq_psdRpow sepTargetY.h1.1 (1 - (21 / 50)),
      psdRpow_eq_of_unitary_diag sepTargetY.h1.1 hU_mem dD hD_sp (1 - (21 / 50))]
    have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ) = U * diagonal ![(1 : ℂ), 1, 1] * Uᴴ := by
      have hd1 : diagonal ![(1 : ℂ), 1, 1] = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd1, Matrix.mul_one, hU_mul']
    have hDub_sp : D_ub =
        U * diagonal ![((1 + εD : ℝ) : ℂ), (εD : ℂ), (εD : ℂ)] * Uᴴ := by
      dsimp only [D_ub]
      conv_lhs => rw [hproj, hone]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero,
          Complex.ofReal_add, Complex.ofReal_one]
    rw [LoewnerLE, hDub_sp, ← Matrix.sub_mul, ← Matrix.mul_sub]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    have hη_pos : 0 < η := Real.rpow_pos_of_pos sepBaseR_pos _
    have hη_le : η ≤ 1 / 4 := sep_neg_exp_lt_quarter (by norm_num : (1 / 5 : ℝ) ≤ 1000)
    have hsub_diag :
        diagonal ![((1 + εD : ℝ) : ℂ), (εD : ℂ), (εD : ℂ)] -
        diagonal (fun i => ((if 0 < dD i then (dD i) ^ (1 - (21 / 50 : ℝ)) else 0 : ℝ) : ℂ)) =
        diagonal (fun i =>
          ((((if i = 0 then 1 + εD else εD) -
            (if 0 < dD i then (dD i) ^ (1 - (21 / 50 : ℝ)) else 0) : ℝ) : ℂ))) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          sub_zero, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
    rw [hsub_diag, Matrix.posSemidef_diagonal_iff]
    intro i
    have h_eta_pow : (η / 3) ^ (1 - (21 / 50 : ℝ)) ≤ εD := by
      calc (η / 3) ^ (1 - (21 / 50 : ℝ)) ≤ η ^ (1 - (21 / 50 : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = εD := by
            dsimp only [η, εD]; rw [← Real.rpow_mul (le_of_lt sepBaseR_pos)]; norm_num
    fin_cases i
    · have hp0 : 0 < 1 - (2 / 3) * η := by linarith
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, dD, Matrix.cons_val_zero, hp0]
      have hrp : (1 - (2 / 3) * η) ^ (1 - (21 / 50 : ℝ)) ≤ 1 :=
        Real.rpow_le_one (le_of_lt hp0) (by linarith) (by norm_num)
      have h0 : (0 : ℝ) ≤ 1 + εD - (1 - (2 / 3) * η) ^ (1 - (21 / 50 : ℝ)) := by
        linarith [hrp, hεD_nn]
      exact_mod_cast h0
    · have hp1 : 0 < η / 3 := by positivity
      simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, dD, Matrix.cons_val_one,
        Matrix.cons_val_zero, hp1]
      exact_mod_cast sub_nonneg.mpr h_eta_pow
    · have hp2 : 0 < η / 3 := by positivity
      simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, dD, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, hp2]
      exact_mod_cast sub_nonneg.mpr h_eta_pow
  -- Combine `0 ≤ C^{21/50} ≤ C_ub` and `0 ≤ D^{29/50} ≤ D_ub`:
  have hDub_psd : D_ub.PosSemidef :=
    (vecProj_posSemidef _).add (Matrix.PosSemidef.one.smul (by exact_mod_cast hεD_nn))
  have hstep1 : (matRpow sepTargetY.state0 (21 / 50) *
      matRpow sepTargetY.state1 (1 - (21 / 50))).trace.re ≤
      (matRpow sepTargetY.state0 (21 / 50) * D_ub).trace.re := by
    let SC := CFC.sqrt (matRpow sepTargetY.state0 (21 / 50))
    have hSC_herm := (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (matRpow sepTargetY.state0 (21 / 50)))).isHermitian.eq
    have hSC_sq := CFC.sqrt_mul_sqrt_self _ (matRpow_posSemidef sepTargetY.state0 (21 / 50)).nonneg
    have hle := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hD_rpow_le SC)
    have hcyc : ∀ Z : Matrix (Fin 3) (Fin 3) ℂ,
        (SC * Z * SCᴴ).trace = (matRpow sepTargetY.state0 (21 / 50) * Z).trace := by
      intro Z; rw [hSC_herm, Matrix.trace_mul_cycle SC Z SC, hSC_sq]
    rwa [hcyc, hcyc] at hle
  have hstep2 : (matRpow sepTargetY.state0 (21 / 50) * D_ub).trace.re ≤ (C_ub * D_ub).trace.re := by
    let SD := CFC.sqrt D_ub
    have hSD_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D_ub)).isHermitian.eq
    have hSD_sq := CFC.sqrt_mul_sqrt_self D_ub hDub_psd.nonneg
    have hle := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hC_rpow_le SD)
    have hcyc : ∀ Z : Matrix (Fin 3) (Fin 3) ℂ, (SD * Z * SDᴴ).trace = (Z * D_ub).trace := by
      intro Z
      rw [hSD_herm, Matrix.trace_mul_comm (SD * Z) SD, ← Matrix.mul_assoc, hSD_sq,
        Matrix.trace_mul_comm]
    rwa [hcyc, hcyc] at hle
  -- Compute `(C_ub * D_ub).trace.re` explicitly on `Fin 3`:
  have hCD_val : (C_ub * D_ub).trace.re =
      (sepBaseR ^ (-(5 / 2 : ℝ) / 2)) ^ 2 +
      sepBaseR ^ (-42 / 25 : ℝ) * (sepBaseR ^ (-(4 / 5 : ℝ) / 2)) ^ 2 +
      sepBaseR ^ (-420 : ℝ) *
        (Real.sqrt (1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)))) ^ 2 +
      εD * (1 + sepBaseR ^ (-42 / 25 : ℝ) + sepBaseR ^ (-420 : ℝ)) := by
    let c₁ : ℝ := sepBaseR ^ (-42 / 25 : ℝ)
    let c₂ : ℝ := sepBaseR ^ (-420 : ℝ)
    let b₀ : ℝ := sepBaseR ^ (-(5 / 2 : ℝ) / 2)
    let b₁ : ℝ := sepBaseR ^ (-(4 / 5 : ℝ) / 2)
    let b₂ : ℝ := Real.sqrt (1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)))
    have hC_def : C_ub = diagonal ![(1 : ℂ), (c₁ : ℂ), (c₂ : ℂ)] := rfl
    have hb_def : sepUnitVec (5 / 2) (4 / 5) = ![(b₀ : ℂ), (b₁ : ℂ), (b₂ : ℂ)] := rfl
    dsimp only [D_ub]
    rw [hC_def, hb_def]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, vecProj_apply, RCLike.star_def,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, zero_mul, mul_zero, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Complex.conj_ofReal, smul_eq_mul]
    change (((1 : ℂ) * ((b₀ : ℂ) * (b₀ : ℂ) + (εD : ℂ) * 1) +
        (c₁ : ℂ) * ((b₁ : ℂ) * (b₁ : ℂ) + (εD : ℂ) * 1) +
        (c₂ : ℂ) * ((b₂ : ℂ) * (b₂ : ℂ) + (εD : ℂ) * 1)).re) =
      b₀ ^ 2 + c₁ * b₁ ^ 2 + c₂ * b₂ ^ 2 + εD * (1 + c₁ + c₂)
    norm_cast; ring
  have ht1 : (sepBaseR ^ (-(5 / 2 : ℝ) / 2)) ^ 2 ≤ sepBaseR ^ (-62 / 25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)
  have ht2 : sepBaseR ^ (-42 / 25 : ℝ) * (sepBaseR ^ (-(4 / 5 : ℝ) / 2)) ^ 2 =
      sepBaseR ^ (-62 / 25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos), ← Real.rpow_add sepBaseR_pos]
    norm_num
  have ht3 : sepBaseR ^ (-420 : ℝ) *
      (Real.sqrt (1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)))) ^ 2 ≤
      sepBaseR ^ (-62 / 25 : ℝ) := by
    have hrad_nn : 0 ≤ 1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)) := by
      linarith [hsum_Y]
    rw [Real.sq_sqrt hrad_nn]
    have hle1 : 1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)) ≤ 1 := by
      have h1 := Real.rpow_pos_of_pos sepBaseR_pos (-(5 / 2 : ℝ))
      have h2 := Real.rpow_pos_of_pos sepBaseR_pos (-(4 / 5 : ℝ))
      linarith [h1, h2]
    calc sepBaseR ^ (-420 : ℝ) * (1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)))
        ≤ sepBaseR ^ (-420 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg (le_of_lt sepBaseR_pos) (-420 : ℝ))
      _ ≤ sepBaseR ^ (-62 / 25 : ℝ) := by
          rw [mul_one]
          exact Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)
  have ht4 : εD * (1 + sepBaseR ^ (-42 / 25 : ℝ) + sepBaseR ^ (-420 : ℝ)) ≤
      sepBaseR ^ (-62 / 25 : ℝ) := by
    have h1 : sepBaseR ^ (-42 / 25 : ℝ) ≤ 1 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one)
        (by norm_num : (-42 / 25 : ℝ) ≤ 0)) (by rw [Real.rpow_zero])
    have h2 : sepBaseR ^ (-420 : ℝ) ≤ 1 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one)
        (by norm_num : (-420 : ℝ) ≤ 0)) (by rw [Real.rpow_zero])
    have h3_le_R : (3 : ℝ) ≤ sepBaseR := sepBaseR_ge_three
    calc εD * (1 + sepBaseR ^ (-42 / 25 : ℝ) + sepBaseR ^ (-420 : ℝ))
        ≤ εD * 3 := mul_le_mul_of_nonneg_left (by linarith [h1, h2]) hεD_nn
      _ ≤ εD * sepBaseR ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_left h3_le_R hεD_nn
      _ = sepBaseR ^ (-579 : ℝ) := by dsimp only [εD]; rw [← Real.rpow_add sepBaseR_pos]; norm_num
      _ ≤ sepBaseR ^ (-62 / 25 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by norm_num)
  unfold petzMoment
  calc (matRpow sepTargetY.state0 (21 / 50) *
        matRpow sepTargetY.state1 (1 - (21 / 50))).trace.re
      ≤ (C_ub * D_ub).trace.re := le_trans hstep1 hstep2
    _ = (sepBaseR ^ (-(5 / 2 : ℝ) / 2)) ^ 2 +
        sepBaseR ^ (-42 / 25 : ℝ) * (sepBaseR ^ (-(4 / 5 : ℝ) / 2)) ^ 2 +
        sepBaseR ^ (-420 : ℝ) *
          (Real.sqrt (1 - sepBaseR ^ (-(5 / 2 : ℝ)) - sepBaseR ^ (-(4 / 5 : ℝ)))) ^ 2 +
        εD * (1 + sepBaseR ^ (-42 / 25 : ℝ) + sepBaseR ^ (-420 : ℝ)) := hCD_val
    _ ≤ sepBaseR ^ (-62 / 25 : ℝ) + sepBaseR ^ (-62 / 25 : ℝ) +
        sepBaseR ^ (-62 / 25 : ℝ) + sepBaseR ^ (-62 / 25 : ℝ) :=
        add_le_add (add_le_add (add_le_add ht1 (le_of_eq ht2)) ht3) ht4
    _ = 4 * sepBaseR ^ (-62 / 25 : ℝ) := by ring

set_option maxHeartbeats 600000 in
/-- **Finitary `M_2(ℂ) ⊕ M_1(ℂ)` Rate Upper Bound Theorem**:
Every exact `n → m` (`n ≥ 1`) conversion of `sepSourceX^{\otimes n}` into `sepTargetY^{\otimes m}`
mediated by `M_2(ℂ) ⊕ M_1(ℂ)` satisfies
`(m : ℝ) / (n : ℝ) ≤ (1.27 + 1.75 * 0.415 / 0.99) / 2.46 + 0.03 / (2.46 * (n : ℝ))`,
and in particular `(m : ℝ) / (n : ℝ) < 41 / 50 = 0.82` for every `n ≥ 3`. -/
theorem two_plus_one_finitary_rate_ub {n m : ℕ} (hn : 1 ≤ n)
    (Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1])
    (h0 : Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
      tensorPowerMat sepTargetY.state0 m)
    (h1 : Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
      tensorPowerMat sepTargetY.state1 m) :
    (m : ℝ) / (n : ℝ) ≤
      (1.27 + 1.75 * 0.415 / 0.99) / 2.46 + 0.03 / (2.46 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  let r_lim : ℝ := (1.27 + 1.75 * 0.415 / 0.99) / 2.46 + 0.03 / (2.46 * (n : ℝ))
  by_contra h_gt
  have hm_div_gt : r_lim < (m : ℝ) / (n : ℝ) := not_le.mp h_gt
  have hr_lim_gt : (4 / 5 : ℝ) < r_lim := by
    dsimp only [r_lim]
    have h0 : (0 : ℝ) < 0.03 / (2.46 * (n : ℝ)) := by positivity
    have hbase : (4 / 5 : ℝ) < (1.27 + 1.75 * 0.415 / 0.99) / 2.46 := by norm_num
    linarith
  have hm_gt : (4 / 5 : ℝ) * (n : ℝ) < (m : ℝ) := by
    have := (lt_div_iff₀ hn_pos).mp (lt_trans hr_lim_gt hm_div_gt)
    linarith
  let A_n := tensorPowerMat sepSourceX.state0 n
  let B_n := tensorPowerMat sepSourceX.state1 n
  let C_m := tensorPowerMat sepTargetY.state0 m
  let D_m := tensorPowerMat sepTargetY.state1 m
  have hAn_psd : A_n.PosSemidef := tensorPowerMat_posSemidef sepSourceX.h0.1 n
  have hBn_pd : B_n.PosDef := tensorPowerMat_posDef sepSourceX_state1_faithful.1 n
  let Z₀ := Ch.encTotal.apply A_n
  let Z₁ := Ch.encTotal.apply B_n
  let ρ₂ : Matrix (Fin 2) (Fin 2) ℂ := (Ch.enc 0).apply A_n
  let σ₂ : Matrix (Fin 2) (Fin 2) ℂ := (Ch.enc 0).apply B_n
  let ρ₁ : Matrix (Fin 1) (Fin 1) ℂ := (Ch.enc 1).apply A_n
  let σ₁ : Matrix (Fin 1) (Fin 1) ℂ := (Ch.enc 1).apply B_n
  have hρ₂_psd : ρ₂.PosSemidef := (Ch.enc 0).apply_posSemidef hAn_psd
  have hσ₂_psd : σ₂.PosSemidef := (Ch.enc 0).apply_posSemidef hBn_pd.posSemidef
  have hρ₁_psd : ρ₁.PosSemidef := (Ch.enc 1).apply_posSemidef hAn_psd
  have hσ₁_psd : σ₁.PosSemidef := (Ch.enc 1).apply_posSemidef hBn_pd.posSemidef
  have hker₂ : ∀ x : Fin 2 → ℂ, σ₂ *ᵥ x = 0 → ρ₂ *ᵥ x = 0 :=
    fun _ hx => cpMap_ker_sub_of_posDef (Ch.enc 0) hAn_psd hBn_pd hx
  obtain ⟨u, v, p₁, p₂, q₁, q₂, hu, hv, hp₁, hp₂, hq₁, hq₂, hord, hρ₂_eq, hσ₂_eq⟩ :=
    exists_fin2_rankOne_decomp hρ₂_psd hσ₂_psd hker₂
  obtain ⟨⟨E₂, hE₂_psd, hB₂, hE₂_tr⟩, hsand₂⟩ :=
    fin2_rankOne_petz_sandwich hu hv hp₁ hp₂ hq₁ hq₂ hord
  rw [← hρ₂_eq, ← hσ₂_eq] at hB₂ hsand₂
  have ht_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hp₀, hq₀, _, ⟨E₁, hE₁_psd, hB₁, hE₁_tr⟩⟩ :=
    petzMoment_fin1_and_witness hρ₁_psd hσ₁_psd ht_half
  let p₀ := (ρ₁ 0 0).re
  let q₀ := (σ₁ 0 0).re
  -- Assemble block-diagonal geometric witness `E_Z` on `BlockDiagIdx ![2, 1]`:
  let E_blk : ∀ ℓ : Fin 2, Matrix (Fin (![2, 1] ℓ)) (Fin (![2, 1] ℓ)) ℂ
    | ⟨0, _⟩ => E₂
    | ⟨1, _⟩ => E₁
  let E_Z : Matrix (BlockDiagIdx ![2, 1]) (BlockDiagIdx ![2, 1]) ℂ :=
    ∑ ℓ : Fin 2, blockEmbed ![2, 1] ℓ * E_blk ℓ * (blockEmbed ![2, 1] ℓ)ᴴ
  have hEZ_psd : E_Z.PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun ℓ _ => ?_
    fin_cases ℓ
    · exact hE₂_psd.mul_mul_conjTranspose_same _
    · exact hE₁_psd.mul_mul_conjTranspose_same _
  have hBZ : (Matrix.fromBlocks Z₀ E_Z E_Z Z₁).PosSemidef := by
    have hZ₀_sum := Ch.encTotal_apply A_n
    have hZ₁_sum := Ch.encTotal_apply B_n
    have hEq_blk : Matrix.fromBlocks Z₀ E_Z E_Z Z₁ =
        ∑ ℓ : Fin 2,
          (Matrix.fromBlocks (blockEmbed ![2, 1] ℓ) 0 0 (blockEmbed ![2, 1] ℓ)) *
          Matrix.fromBlocks ((Ch.enc ℓ).apply A_n) (E_blk ℓ) (E_blk ℓ) ((Ch.enc ℓ).apply B_n) *
          (Matrix.fromBlocks (blockEmbed ![2, 1] ℓ) 0 0 (blockEmbed ![2, 1] ℓ))ᴴ := by
      have hterm : ∀ ℓ : Fin 2,
          (Matrix.fromBlocks (blockEmbed ![2, 1] ℓ) 0 0 (blockEmbed ![2, 1] ℓ)) *
          Matrix.fromBlocks ((Ch.enc ℓ).apply A_n) (E_blk ℓ) (E_blk ℓ) ((Ch.enc ℓ).apply B_n) *
          (Matrix.fromBlocks (blockEmbed ![2, 1] ℓ) 0 0 (blockEmbed ![2, 1] ℓ))ᴴ =
          Matrix.fromBlocks
            (blockEmbed ![2, 1] ℓ * (Ch.enc ℓ).apply A_n * (blockEmbed ![2, 1] ℓ)ᴴ)
            (blockEmbed ![2, 1] ℓ * E_blk ℓ * (blockEmbed ![2, 1] ℓ)ᴴ)
            (blockEmbed ![2, 1] ℓ * E_blk ℓ * (blockEmbed ![2, 1] ℓ)ᴴ)
            (blockEmbed ![2, 1] ℓ * (Ch.enc ℓ).apply B_n * (blockEmbed ![2, 1] ℓ)ᴴ) := by
        intro ℓ
        rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp [Matrix.mul_assoc]
      simp_rw [hterm]
      dsimp only [Z₀, Z₁, E_Z]
      rw [hZ₀_sum, hZ₁_sum]
      ext (p | p) (q | q) <;> simp [Matrix.sum_apply]
    rw [hEq_blk]
    refine Matrix.posSemidef_sum Finset.univ fun ℓ _ => ?_
    fin_cases ℓ
    · exact hB₂.mul_mul_conjTranspose_same _
    · exact hB₁.mul_mul_conjTranspose_same _
  -- Push `fromBlocks Z₀ E_Z E_Z Z₁ ≥ 0` through `Ch.decTotal`:
  let F := Ch.decTotal.apply E_Z
  have hF_psd : F.PosSemidef := Ch.decTotal.apply_posSemidef hEZ_psd
  have hBF_out : (Matrix.fromBlocks C_m F F D_m).PosSemidef := by
    have hpush := cptp_fromBlocks_posSemidef Ch.decTotal hBZ
    have hdec0 : Ch.decTotal.apply Z₀ = C_m := by
      dsimp only [Z₀, C_m]; rw [← CPTPMap.comp_apply]; exact h0
    have hdec1 : Ch.decTotal.apply Z₁ = D_m := by
      dsimp only [Z₁, D_m]; rw [← CPTPMap.comp_apply]; exact h1
    rwa [hdec0, hdec1] at hpush
  have hF_ub := sepTargetY_block_trace_ub hF_psd hBF_out
  have hF_tr : F.trace.re =
      Real.sqrt (p₁ * q₁) + Real.sqrt (p₂ * q₂) + Real.sqrt (p₀ * q₀) := by
    dsimp only [F]
    rw [Ch.decTotal.apply_trace]
    dsimp only [E_Z]
    rw [Matrix.trace_sum, Fin.sum_univ_two, Complex.add_re]
    have h0_tr : (blockEmbed ![2, 1] 0 * E_blk 0 * (blockEmbed ![2, 1] 0)ᴴ).trace = E₂.trace := by
      rw [Matrix.trace_mul_cycle (blockEmbed ![2, 1] 0) _ (blockEmbed ![2, 1] 0)ᴴ,
        blockEmbed_conjTranspose_mul_self, Matrix.one_mul]; rfl
    have h1_tr : (blockEmbed ![2, 1] 1 * E_blk 1 * (blockEmbed ![2, 1] 1)ᴴ).trace = E₁.trace := by
      rw [Matrix.trace_mul_cycle (blockEmbed ![2, 1] 1) _ (blockEmbed ![2, 1] 1)ᴴ,
        blockEmbed_conjTranspose_mul_self, Matrix.one_mul]; rfl
    rw [h0_tr, h1_tr, hE₂_tr, hE₁_tr]
  -- Also `p₀ + p₁ + p₂ = Tr(Z₀) = 1` and `q₀ + q₁ + q₂ = Tr(Z₁) = 1`:
  have hp_sum1 : p₁ + p₂ + p₀ = 1 := by
    have hZ₀_st : IsQuantumState Z₀ :=
      Ch.encTotal.apply_isQuantumState (tensorPowerMat_isQuantumState sepSourceX.h0 n)
    have htr := congr_arg Complex.re hZ₀_st.2
    dsimp only [Z₀] at htr
    rw [Ch.encTotal_apply, Matrix.trace_sum, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at htr
    have h0' : (blockEmbed ![2, 1] 0 * (Ch.enc 0).apply A_n * (blockEmbed ![2, 1] 0)ᴴ).trace.re =
        p₁ + p₂ := by
      rw [Matrix.trace_mul_cycle (blockEmbed ![2, 1] 0) _ (blockEmbed ![2, 1] 0)ᴴ,
        blockEmbed_conjTranspose_mul_self, Matrix.one_mul]
      change ρ₂.trace.re = p₁ + p₂
      have hu_tr : (vecProj u).trace = 1 := by
        rw [star_dotProduct_self_eq_sum_norm_sq] at hu; rw [vecProj_trace]; exact_mod_cast hu
      have hv_tr : (vecProj v).trace = 1 := by
        rw [star_dotProduct_self_eq_sum_norm_sq] at hv; rw [vecProj_trace]; exact_mod_cast hv
      rw [hρ₂_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hu_tr, hv_tr]; simp
    have h1' : (blockEmbed ![2, 1] 1 * (Ch.enc 1).apply A_n * (blockEmbed ![2, 1] 1)ᴴ).trace.re =
        p₀ := by
      rw [Matrix.trace_mul_cycle (blockEmbed ![2, 1] 1) _ (blockEmbed ![2, 1] 1)ᴴ,
        blockEmbed_conjTranspose_mul_self, Matrix.one_mul]
      change ρ₁.trace.re = p₀
      simp [p₀, Matrix.trace]
    linarith
  have hq_sum1 : q₁ + q₂ + q₀ = 1 := by
    have hZ₁_st : IsQuantumState Z₁ :=
      Ch.encTotal.apply_isQuantumState (tensorPowerMat_isQuantumState sepSourceX.h1 n)
    have htr := congr_arg Complex.re hZ₁_st.2
    dsimp only [Z₁] at htr
    rw [Ch.encTotal_apply, Matrix.trace_sum, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at htr
    have h0' : (blockEmbed ![2, 1] 0 * (Ch.enc 0).apply B_n * (blockEmbed ![2, 1] 0)ᴴ).trace.re =
        q₁ + q₂ := by
      rw [Matrix.trace_mul_cycle (blockEmbed ![2, 1] 0) _ (blockEmbed ![2, 1] 0)ᴴ,
        blockEmbed_conjTranspose_mul_self, Matrix.one_mul]
      change σ₂.trace.re = q₁ + q₂
      have hu_tr : (vecProj u).trace = 1 := by
        rw [star_dotProduct_self_eq_sum_norm_sq] at hu; rw [vecProj_trace]; exact_mod_cast hu
      have hv_tr : (vecProj v).trace = 1 := by
        rw [star_dotProduct_self_eq_sum_norm_sq] at hv; rw [vecProj_trace]; exact_mod_cast hv
      rw [hσ₂_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hu_tr, hv_tr]; simp
    have h1' : (blockEmbed ![2, 1] 1 * (Ch.enc 1).apply B_n * (blockEmbed ![2, 1] 1)ᴴ).trace.re =
        q₀ := by
      rw [Matrix.trace_mul_cycle (blockEmbed ![2, 1] 1) _ (blockEmbed ![2, 1] 1)ᴴ,
        blockEmbed_conjTranspose_mul_self, Matrix.one_mul]
      change σ₁.trace.re = q₀
      simp [q₀, Matrix.trace]
    linarith
  -- Bound each diagonal geometric term `p_i ^ t * q_i ^ (1 - t)` at `t₀ = 1/200` and `t₁ = 199/200`:
  have h6_lt_R : (6 : ℝ) ≤ sepBaseR := sepBaseR_ge_six
  have hsqrt_bound : Real.sqrt (p₁ * q₁) + Real.sqrt (p₂ * q₂) + Real.sqrt (p₀ * q₀) ≤
      sepBaseR ^ (-499 * (m : ℝ)) := by
    rw [← hF_tr]
    calc F.trace.re ≤ (6 * sepBaseR ^ (-500 : ℝ)) ^ m := hF_ub
      _ ≤ (sepBaseR ^ (1 : ℝ) * sepBaseR ^ (-500 : ℝ)) ^ m := by
          rw [Real.rpow_one]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right h6_lt_R (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)) m
      _ = sepBaseR ^ (-499 * (m : ℝ)) := by
          rw [← Real.rpow_add sepBaseR_pos, ← Real.rpow_natCast,
            ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
          congr 1; ring
  have h_diag_term : ∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      Real.sqrt (p * q) ≤ sepBaseR ^ (-499 * (m : ℝ)) →
      p ^ (1 / 200 : ℝ) * q ^ (1 - (1 / 200 : ℝ)) ≤ sepBaseR ^ (-4.99 * (m : ℝ)) ∧
      p ^ (199 / 200 : ℝ) * q ^ (1 - (199 / 200 : ℝ)) ≤ sepBaseR ^ (-4.99 * (m : ℝ)) := by
    intro p q hp hp1 hq hq1 hsq
    have hpow_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → b ≤ 1 →
        Real.sqrt (a * b) ≤ sepBaseR ^ (-499 * (m : ℝ)) →
        a ^ (1 / 200 : ℝ) * b ^ (199 / 200 : ℝ) ≤ sepBaseR ^ (-4.99 * (m : ℝ)) := by
      intro a b ha hb hb1 hab
      have hb_pow : b ^ (199 / 200 : ℝ) ≤ b ^ (1 / 200 : ℝ) := by
        by_cases hb0 : b = 0
        · simp [hb0]
        · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hb (Ne.symm hb0)) hb1 (by norm_num)
      calc a ^ (1 / 200 : ℝ) * b ^ (199 / 200 : ℝ)
          ≤ a ^ (1 / 200 : ℝ) * b ^ (1 / 200 : ℝ) :=
            mul_le_mul_of_nonneg_left hb_pow (Real.rpow_nonneg ha _)
        _ = (Real.sqrt (a * b)) ^ (1 / 100 : ℝ) := by
            rw [← Real.mul_rpow ha hb, Real.sqrt_eq_rpow,
              ← Real.rpow_mul (mul_nonneg ha hb)]
            norm_num
        _ ≤ (sepBaseR ^ (-499 * (m : ℝ))) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _) hab (by norm_num)
        _ = sepBaseR ^ (-4.99 * (m : ℝ)) := by
            rw [← Real.rpow_mul (le_of_lt sepBaseR_pos)]; congr 1; ring
    refine ⟨by
      have hexp0 : 1 - (1 / 200 : ℝ) = 199 / 200 := by norm_num
      rw [hexp0]; exact hpow_le hp hq hq1 hsq, ?_⟩
    have hcomm : q ^ (1 / 200 : ℝ) * p ^ (199 / 200 : ℝ) ≤ sepBaseR ^ (-4.99 * (m : ℝ)) :=
      hpow_le hq hp hp1 (by rwa [mul_comm])
    have hexp : 1 - (199 / 200 : ℝ) = 1 / 200 := by norm_num
    rw [hexp, mul_comm]
    exact hcomm
  have h1_diag := h_diag_term hp₁ (by linarith) hq₁ (by linarith)
    (by linarith [Real.sqrt_nonneg (p₂ * q₂), Real.sqrt_nonneg (p₀ * q₀)])
  have h2_diag := h_diag_term hp₂ (by linarith) hq₂ (by linarith)
    (by linarith [Real.sqrt_nonneg (p₁ * q₁), Real.sqrt_nonneg (p₀ * q₀)])
  have h0_diag := h_diag_term hp₀ (by linarith) hq₀ (by linarith)
    (by linarith [Real.sqrt_nonneg (p₁ * q₁), Real.sqrt_nonneg (p₂ * q₂)])
  -- Exact powers of `sepBaseR = 2^100`: `4 = R^{0.02}`, `8 = R^{0.03}`, `2 = R^{0.01}`, `32 = R^{0.05}`:
  have hR_001 : sepBaseR ^ (0.01 : ℝ) = 2 := by rw [sepBaseR_rpow_eq_two_rpow]; norm_num
  have hR_002 : sepBaseR ^ (0.02 : ℝ) = 4 := by rw [sepBaseR_rpow_eq_two_rpow]; norm_num
  have hR_003 : sepBaseR ^ (0.03 : ℝ) = 8 := by rw [sepBaseR_rpow_eq_two_rpow]; norm_num
  have hR_005 : sepBaseR ^ (0.05 : ℝ) = 32 := by rw [sepBaseR_rpow_eq_two_rpow]; norm_num
  -- Lower bound `W(t) = ‖star u ⬝ᵥ v‖^2 * p₁^t * q₂^{1-t}` at `t₀ = 1/200` and `t₁ = 199/200`:
  let κ := ‖star u ⬝ᵥ v‖ ^ 2
  have hPZ_sum : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      (petzMoment sepSourceX.state0 sepSourceX.state1 t) ^ n ≤
        8 * (p₁ ^ t * q₁ ^ (1 - t) + p₂ ^ t * q₂ ^ (1 - t) + p₀ ^ t * q₀ ^ (1 - t)) +
        4 * (κ * p₁ ^ t * q₂ ^ (1 - t)) ∧
      κ * p₁ ^ t * q₂ ^ (1 - t) ≤ (petzMoment sepTargetY.state0 sepTargetY.state1 t) ^ m := by
    intro t ht
    have hdpi_enc := petzMoment_le_cptp Ch.encTotal hAn_psd hBn_pd.posSemidef ht
    rw [petzMoment_tensorPowerMat sepSourceX.h0.1 sepSourceX.h1.1 n t] at hdpi_enc
    have hdpi_dec := petzMoment_le_cptp Ch.decTotal
      (Ch.encTotal.apply_posSemidef hAn_psd) (Ch.encTotal.apply_posSemidef hBn_pd.posSemidef) ht
    have hdec0 : Ch.decTotal.apply Z₀ = C_m := by
      dsimp only [Z₀, C_m]; rw [← CPTPMap.comp_apply]; exact h0
    have hdec1 : Ch.decTotal.apply Z₁ = D_m := by
      dsimp only [Z₁, D_m]; rw [← CPTPMap.comp_apply]; exact h1
    change petzMoment Z₀ Z₁ t ≤ petzMoment (Ch.decTotal.apply Z₀) (Ch.decTotal.apply Z₁) t at hdpi_dec
    rw [hdec0, hdec1, petzMoment_tensorPowerMat sepTargetY.h0.1 sepTargetY.h1.1 m t] at hdpi_dec
    have hsum_Z := petzMoment_encTotal_eq_sum Ch hAn_psd (fun _ => hBn_pd.posSemidef) t
    rw [Fin.sum_univ_two] at hsum_Z
    change petzMoment Z₀ Z₁ t = petzMoment ρ₂ σ₂ t + petzMoment ρ₁ σ₁ t at hsum_Z
    obtain ⟨_, _, h1_val, _⟩ := petzMoment_fin1_and_witness hρ₁_psd hσ₁_psd ht
    change petzMoment ρ₁ σ₁ t = p₀ ^ t * q₀ ^ (1 - t) at h1_val
    obtain ⟨hW_le, hρ₂_ub⟩ := hsand₂ ht
    constructor
    · have hp₀q₀_nn : 0 ≤ p₀ ^ t * q₀ ^ (1 - t) :=
        mul_nonneg (Real.rpow_nonneg hp₀ _) (Real.rpow_nonneg hq₀ _)
      linarith
    · have hρ₁_nn : 0 ≤ petzMoment ρ₁ σ₁ t := petzMoment_nonneg ρ₁ σ₁ t
      linarith
  have ht₀_mem : (1 / 200 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht₁_mem : (199 / 200 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht_star_mem : (21 / 50 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- Compare `24 * R^{-4.99 m} ≤ (1 / 2) * R^{-3.02 n} ≤ (1 / 2) * R^{-1.27 n}`:
  have h8G_small : 24 * sepBaseR ^ (-4.99 * (m : ℝ)) ≤
      (1 / 2) * sepBaseR ^ (-3.02 * (n : ℝ)) := by
    have h24_le : 24 * sepBaseR ^ (-4.99 * (m : ℝ)) ≤
        sepBaseR ^ (0.05 - 4.99 * (m : ℝ)) := by
      have hexp : (0.05 : ℝ) - 4.99 * (m : ℝ) = 0.05 + (-4.99 * (m : ℝ)) := by ring
      rw [hexp, Real.rpow_add sepBaseR_pos, hR_005]
      exact mul_le_mul_of_nonneg_right (by norm_num : (24 : ℝ) ≤ 32)
        (Real.rpow_nonneg (le_of_lt sepBaseR_pos) _)
    have hhalf_eq : (1 / 2 : ℝ) * sepBaseR ^ (-3.02 * (n : ℝ)) =
        sepBaseR ^ (-3.02 * (n : ℝ) - 0.01) := by
      rw [sub_eq_add_neg, Real.rpow_add sepBaseR_pos, Real.rpow_neg (le_of_lt sepBaseR_pos),
        hR_001]
      ring
    rw [hhalf_eq]
    refine le_trans h24_le (Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) ?_)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [hm_gt]
  -- Evaluate `(R^{-1.25} / 4)^n = R^{-1.27 n}` and `(R^{-3} / 4)^n = R^{-3.02 n}`:
  have hPX0_n : sepBaseR ^ (-1.27 * (n : ℝ)) ≤
      (petzMoment sepSourceX.state0 sepSourceX.state1 (1 / 200)) ^ n := by
    have hbase : sepBaseR ^ (-1.27 : ℝ) = sepBaseR ^ (-5 / 4 : ℝ) / 4 := by
      have hexp : (-1.27 : ℝ) = (-5 / 4 : ℝ) - 0.02 := by norm_num
      rw [hexp, Real.rpow_sub sepBaseR_pos, hR_002]
    have hpow : sepBaseR ^ (-1.27 * (n : ℝ)) = (sepBaseR ^ (-1.27 : ℝ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    rw [hpow, hbase]
    exact pow_le_pow_left₀ (by positivity) sepSourceX_petz_t0_lb n
  have hPX1_n : sepBaseR ^ (-3.02 * (n : ℝ)) ≤
      (petzMoment sepSourceX.state0 sepSourceX.state1 (199 / 200)) ^ n := by
    have hbase : sepBaseR ^ (-3.02 : ℝ) = sepBaseR ^ (-3 : ℝ) / 4 := by
      have hexp : (-3.02 : ℝ) = (-3 : ℝ) - 0.02 := by norm_num
      rw [hexp, Real.rpow_sub sepBaseR_pos, hR_002]
    have hpow : sepBaseR ^ (-3.02 * (n : ℝ)) = (sepBaseR ^ (-3.02 : ℝ)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
    rw [hpow, hbase]
    exact pow_le_pow_left₀ (by positivity) sepSourceX_petz_t1_lb n
  have h302_le_127 : sepBaseR ^ (-3.02 * (n : ℝ)) ≤ sepBaseR ^ (-1.27 * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt sepBaseR_gt_one) (by nlinarith)
  have hW_t0 : sepBaseR ^ (-1.27 * (n : ℝ) - 0.03) ≤
      κ * p₁ ^ (1 / 200 : ℝ) * q₂ ^ (1 - (1 / 200 : ℝ)) := by
    have h1 := (hPZ_sum ht₀_mem).1
    have h8G : 8 * (p₁ ^ (1 / 200 : ℝ) * q₁ ^ (1 - (1 / 200 : ℝ)) +
        p₂ ^ (1 / 200 : ℝ) * q₂ ^ (1 - (1 / 200 : ℝ)) +
        p₀ ^ (1 / 200 : ℝ) * q₀ ^ (1 - (1 / 200 : ℝ))) ≤
        (1 / 2) * sepBaseR ^ (-1.27 * (n : ℝ)) := by
      linarith [h1_diag.1, h2_diag.1, h0_diag.1, h8G_small, h302_le_127]
    have h4W : (1 / 2) * sepBaseR ^ (-1.27 * (n : ℝ)) ≤
        4 * (κ * p₁ ^ (1 / 200 : ℝ) * q₂ ^ (1 - (1 / 200 : ℝ))) := by linarith
    have h8_eq : sepBaseR ^ (-1.27 * (n : ℝ) - 0.03) =
        (1 / 8) * sepBaseR ^ (-1.27 * (n : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add sepBaseR_pos, Real.rpow_neg (le_of_lt sepBaseR_pos),
        hR_003]
      ring
    rw [h8_eq]; linarith
  have hW_t1 : sepBaseR ^ (-3.02 * (n : ℝ) - 0.03) ≤
      κ * p₁ ^ (199 / 200 : ℝ) * q₂ ^ (1 - (199 / 200 : ℝ)) := by
    have h1 := (hPZ_sum ht₁_mem).1
    have h8G : 8 * (p₁ ^ (199 / 200 : ℝ) * q₁ ^ (1 - (199 / 200 : ℝ)) +
        p₂ ^ (199 / 200 : ℝ) * q₂ ^ (1 - (199 / 200 : ℝ)) +
        p₀ ^ (199 / 200 : ℝ) * q₀ ^ (1 - (199 / 200 : ℝ))) ≤
        (1 / 2) * sepBaseR ^ (-3.02 * (n : ℝ)) := by
      linarith [h1_diag.2, h2_diag.2, h0_diag.2, h8G_small]
    have h4W : (1 / 2) * sepBaseR ^ (-3.02 * (n : ℝ)) ≤
        4 * (κ * p₁ ^ (199 / 200 : ℝ) * q₂ ^ (1 - (199 / 200 : ℝ))) := by linarith
    have h8_eq : sepBaseR ^ (-3.02 * (n : ℝ) - 0.03) =
        (1 / 8) * sepBaseR ^ (-3.02 * (n : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add sepBaseR_pos, Real.rpow_neg (le_of_lt sepBaseR_pos),
        hR_003]
      ring
    rw [h8_eq]; linarith
  -- Upper bound `W(21/50) ≤ R^{-2.46 m}`:
  have hW_tstar_ub : κ * p₁ ^ (21 / 50 : ℝ) * q₂ ^ (1 - (21 / 50 : ℝ)) ≤
      sepBaseR ^ (-2.46 * (m : ℝ)) := by
    have h2 := (hPZ_sum ht_star_mem).2
    have hPY_m : (petzMoment sepTargetY.state0 sepTargetY.state1 (21 / 50)) ^ m ≤
        sepBaseR ^ (-2.46 * (m : ℝ)) := by
      have hbase : 4 * sepBaseR ^ (-62 / 25 : ℝ) = sepBaseR ^ (-2.46 : ℝ) := by
        rw [← hR_002, ← Real.rpow_add sepBaseR_pos]; congr 1; norm_num
      have hpow : sepBaseR ^ (-2.46 * (m : ℝ)) = (sepBaseR ^ (-2.46 : ℝ)) ^ m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt sepBaseR_pos)]
      rw [hpow, ← hbase]
      exact pow_le_pow_left₀ (petzMoment_nonneg _ _ _) sepTargetY_petz_tstar_ub m
    exact le_trans h2 hPY_m
  -- Strict positivity of `κ`, `p₁`, `q₂` from `0 < W(1/200)`:
  have hW0_pos : 0 < κ * p₁ ^ (1 / 200 : ℝ) * q₂ ^ (1 - (1 / 200 : ℝ)) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos sepBaseR_pos _) hW_t0
  have hκ_pos : 0 < κ := by
    by_contra h0'; have : κ = 0 := le_antisymm (not_lt.mp h0') (sq_nonneg _)
    rw [this, zero_mul, zero_mul] at hW0_pos; exact lt_irrefl 0 hW0_pos
  have hp₁_pos : 0 < p₁ := by
    by_contra h0'; have : p₁ = 0 := le_antisymm (not_lt.mp h0') hp₁
    rw [this, Real.zero_rpow (by norm_num), mul_zero, zero_mul] at hW0_pos
    exact lt_irrefl 0 hW0_pos
  have hq₂_pos : 0 < q₂ := by
    by_contra h0'; have : q₂ = 0 := le_antisymm (not_lt.mp h0') hq₂
    rw [this, Real.zero_rpow (by norm_num), mul_zero] at hW0_pos
    exact lt_irrefl 0 hW0_pos
  -- Interpolate `t_* = 21/50 = (1 - β) * (1/200) + β * (199/200)` with `β = 0.415 / 0.99`:
  let β : ℝ := 0.415 / 0.99
  let α : ℝ := 1 - β
  have hα_pos : 0 < α := by dsimp only [α, β]; norm_num
  have hβ_pos : 0 < β := by dsimp only [β]; norm_num
  have hW_interp :
      (κ * p₁ ^ (1 / 200 : ℝ) * q₂ ^ (1 - (1 / 200 : ℝ))) ^ α *
      (κ * p₁ ^ (199 / 200 : ℝ) * q₂ ^ (1 - (199 / 200 : ℝ))) ^ β =
      κ * p₁ ^ (21 / 50 : ℝ) * q₂ ^ (1 - (21 / 50 : ℝ)) := by
    rw [Real.mul_rpow (mul_nonneg (le_of_lt hκ_pos) (Real.rpow_nonneg hp₁ _))
          (Real.rpow_nonneg hq₂ _),
        Real.mul_rpow (le_of_lt hκ_pos) (Real.rpow_nonneg hp₁ _),
        Real.mul_rpow (mul_nonneg (le_of_lt hκ_pos) (Real.rpow_nonneg hp₁ _))
          (Real.rpow_nonneg hq₂ _),
        Real.mul_rpow (le_of_lt hκ_pos) (Real.rpow_nonneg hp₁ _),
        ← Real.rpow_mul (le_of_lt hp₁_pos), ← Real.rpow_mul (le_of_lt hq₂_pos),
        ← Real.rpow_mul (le_of_lt hp₁_pos), ← Real.rpow_mul (le_of_lt hq₂_pos)]
    calc (κ ^ α * p₁ ^ ((1 / 200 : ℝ) * α) * q₂ ^ ((1 - (1 / 200 : ℝ)) * α)) *
          (κ ^ β * p₁ ^ ((199 / 200 : ℝ) * β) * q₂ ^ ((1 - (199 / 200 : ℝ)) * β))
        = (κ ^ α * κ ^ β) *
            (p₁ ^ ((1 / 200 : ℝ) * α) * p₁ ^ ((199 / 200 : ℝ) * β)) *
            (q₂ ^ ((1 - (1 / 200 : ℝ)) * α) * q₂ ^ ((1 - (199 / 200 : ℝ)) * β)) := by ring
      _ = κ * p₁ ^ (21 / 50 : ℝ) * q₂ ^ (1 - (21 / 50 : ℝ)) := by
            rw [← Real.rpow_add hκ_pos, ← Real.rpow_add hp₁_pos, ← Real.rpow_add hq₂_pos]
            have h1 : α + β = 1 := by dsimp only [α, β]; ring
            have h2 : (1 / 200 : ℝ) * α + (199 / 200 : ℝ) * β = 21 / 50 := by
              dsimp only [α, β]; norm_num
            have h3 : (1 - (1 / 200 : ℝ)) * α + (1 - (199 / 200 : ℝ)) * β = 1 - (21 / 50 : ℝ) := by
              dsimp only [α, β]; norm_num
            rw [h1, h2, h3, Real.rpow_one]
  have hW_tstar_lb :
      sepBaseR ^ (-(1.27 + 1.75 * β) * (n : ℝ) - 0.03) ≤
      κ * p₁ ^ (21 / 50 : ℝ) * q₂ ^ (1 - (21 / 50 : ℝ)) := by
    rw [← hW_interp]
    have hL0 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos sepBaseR_pos _)) hW_t0
      (le_of_lt hα_pos)
    have hL1 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos sepBaseR_pos _)) hW_t1
      (le_of_lt hβ_pos)
    have hprod_le := mul_le_mul hL0 hL1 (Real.rpow_nonneg (le_of_lt (Real.rpow_pos_of_pos sepBaseR_pos _)) _)
      (Real.rpow_nonneg (le_of_lt ( mul_pos (mul_pos hκ_pos (Real.rpow_pos_of_pos hp₁_pos _))
        (Real.rpow_pos_of_pos hq₂_pos _))) _)
    have hLHS_eq :
        (sepBaseR ^ (-1.27 * (n : ℝ) - 0.03)) ^ α *
        (sepBaseR ^ (-3.02 * (n : ℝ) - 0.03)) ^ β =
        sepBaseR ^ (-(1.27 + 1.75 * β) * (n : ℝ) - 0.03) := by
      rw [← Real.rpow_mul (le_of_lt sepBaseR_pos), ← Real.rpow_mul (le_of_lt sepBaseR_pos),
        ← Real.rpow_add sepBaseR_pos]
      congr 1; dsimp only [α, β]; ring
    rwa [hLHS_eq] at hprod_le
  have hexp_le :
      -(1.27 + 1.75 * β) * (n : ℝ) - 0.03 ≤ -2.46 * (m : ℝ) :=
    (Real.rpow_le_rpow_left_iff sepBaseR_gt_one).mp (le_trans hW_tstar_lb hW_tstar_ub)
  have hm_le : (m : ℝ) / (n : ℝ) ≤ r_lim := by
    rw [div_le_iff₀ hn_pos]
    dsimp only [r_lim, β]
    have hmul : ((1.27 + 1.75 * 0.415 / 0.99) / 2.46 + 0.03 / (2.46 * (n : ℝ))) * (n : ℝ) =
        ((1.27 + 1.75 * (0.415 / 0.99)) * (n : ℝ) + 0.03) / 2.46 := by
      field_simp [hn_pos.ne']
    rw [hmul, le_div_iff₀ (by norm_num : (0 : ℝ) < 2.46)]
    dsimp only [β] at hexp_le
    linarith
  exact not_lt_of_ge hm_le hm_div_gt

/-- Finitary strict `< 41 / 50 = 0.82` rate bound for every `n ≥ 3`. -/
theorem two_plus_one_finitary_rate_lt_82 {n m : ℕ} (hn : 3 ≤ n)
    (Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1])
    (h0 : Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
      tensorPowerMat sepTargetY.state0 m)
    (h1 : Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
      tensorPowerMat sepTargetY.state1 m) :
    (m : ℝ) / (n : ℝ) < 41 / 50 := by
  have hub := two_plus_one_finitary_rate_ub (by omega : 1 ≤ n) Ch h0 h1
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrem : 0.03 / (2.46 * (n : ℝ)) ≤ 0.03 / (2.46 * 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hnum : ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 + 0.03 / (2.46 * 3) < 41 / 50 := by
    norm_num
  linarith

/-- **Asymptotic `M_2(ℂ) ⊕ M_1(ℂ)` Direct-Sum Memory Rate Upper Bound (`< 0.82`)**:
Every rate `r : ℝ` asymptotically achievable by exact `M_2(ℂ) ⊕ M_1(ℂ)` block-diagonal channels
from `sepSourceX` to `sepTargetY` satisfies
`r ≤ (1.27 + 1.75 * 0.415 / 0.99) / 2.46` and `(1.27 + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50`. -/
theorem two_plus_one_asymptotic_rate_lt {r : ℝ}
    (h_ach : ∀ N : ℕ, ∃ n ≥ N, ∃ m : ℕ,
      r ≤ (m : ℝ) / (n : ℝ) ∧
      ∃ Ch : BlockDiagChannel (Fin n → Fin 3) (Fin m → Fin 3) 2 ![2, 1],
        Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state0 n) =
          tensorPowerMat sepTargetY.state0 m ∧
        Ch.toCPTPMap.apply (tensorPowerMat sepSourceX.state1 n) =
          tensorPowerMat sepTargetY.state1 m) :
    r ≤ ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 ∧
    ((1.27 : ℝ) + 1.75 * 0.415 / 0.99) / 2.46 < 41 / 50 := by
  refine ⟨?_, by norm_num⟩
  by_contra h_gt
  have hε : 0 < r - (1.27 + 1.75 * 0.415 / 0.99) / 2.46 :=
    sub_pos.mpr (not_le.mp h_gt)
  let N₀ : ℕ := Nat.ceil (0.03 / (2.46 * (r - (1.27 + 1.75 * 0.415 / 0.99) / 2.46))) + 1
  obtain ⟨n, hn, m, hr_le, Ch, h0, h1⟩ := h_ach N₀
  have hn1 : 1 ≤ n := by dsimp only [N₀] at hn; omega
  have hub := two_plus_one_finitary_rate_ub hn1 Ch h0 h1
  have hn_gt : 0.03 / (2.46 * (r - (1.27 + 1.75 * 0.415 / 0.99) / 2.46)) < (n : ℝ) := by
    have hceil := Nat.le_ceil (0.03 / (2.46 * (r - (1.27 + 1.75 * 0.415 / 0.99) / 2.46)))
    have hn_cast : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [N₀] at hn_cast
    push_cast at hn_cast
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hrem_lt : 0.03 / (2.46 * (n : ℝ)) < r - (1.27 + 1.75 * 0.415 / 0.99) / 2.46 := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity)).mp hn_gt
    linarith
  linarith

end BlockDiagMemory

