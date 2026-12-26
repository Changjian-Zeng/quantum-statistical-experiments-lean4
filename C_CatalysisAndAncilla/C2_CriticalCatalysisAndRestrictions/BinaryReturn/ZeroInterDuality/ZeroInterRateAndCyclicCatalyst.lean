module

public import ZeroInterDuality.JointExponentFidelityDuality

/-!
# Catalytic Rate Cancellation, Joint-Exponent Slack Transfer, and Universal Cyclic-Shift Catalysis

This module establishes the second pillar of the asymptotic and catalytic conversion theory
for finite-dimensional quantum statistical experiments:

1. **Catalytic Spectral Monotone Cancellation and Universal Rate Upper Bound**:
   - Characterization of fidelity equality (`rootFidelity A B = 1 ↔ A = B` for density matrices),
     ensuring `g_Y(1, 1) > 0` whenever `Y 0 ≠ Y 1`.
   - Pointwise cancellation of finite-dimensional pairwise non-orthogonal catalysts `C` in the
     two-parameter spectral log-moment family `g(u, v)` (`0 ≤ u, v ≤ 1`), yielding the universal
     finite-block and asymptotic rate upper bounds
     `0 ≤ R(X, Y) ≤ R_cat(X, Y) ≤ R_*(X, Y) := inf_{0 ≤ u, v ≤ 1, g_Y(u, v) > 0} g_X(u, v) / g_Y(u, v)`,
     as well as single-shot and equal-block impossibility whenever `g_X(u, v) < g_Y(u, v)` at
     some `(u, v) ∈ [0, 1]²`.

2. **Zero-Intersection Strict Joint-Exponent Slack Transfer Theorem**:
   - Whenever the source experiment `X` has zero support intersection (`g_X(0, 0) > 0`) and
     `g_X(u, v) ≥ R_* g_Y(u, v)` on `[0, 1]²` (`R_* > 0`), every strictly suboptimal rate
     `0 < r < R_*` enjoys a uniform strictly positive potential slack across the entire
     nonnegative exponent quadrant `x, y ≥ 0`:
     `U_X(x, y) ≥ r U_Y(x / r, y / r) + Δ` with `Δ = (1 - r / R_*) g_X(0, 0) > 0`.

3. **Universal `N`-Block-to-Single-Copy Cyclic-Shift Physical Catalyst `CPTPMap` Construction**:
   - For arbitrary number of hypotheses `h ≥ 1`, arbitrary Hilbert-space dimensions `d₁, d₂ ≥ 1`,
     arbitrary valid pairwise non-orthogonal experiments `X : Experiment h d₁` and
     `Y : Experiment h d₂`, and arbitrary block length `N ≥ 1`, exact `N`-block convertibility
     `ExactConvertible (expTensorPow X N) (expTensorPow Y N)` explicitly induces an exact
     finite-Kraus cyclic-shift `CPTPMap` and an orthogonal-label direct-sum catalyst
     `T = (1 / N) ⨁_{j = 0}^{N - 1} X^{⊗ (N - 1 - j)} ⊗ Y^{⊗ j}` of exact dimension
     `∑_{j = 0}^{N - 1} d₁^{N - 1 - j} d₂^j` satisfying `IsValidExperiment T`,
     `IsPairwiseNonOrthogonal T`, `CatalyticConvertibleWith X Y T`, and `CatalyticConvertible X Y`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace ZeroInterDuality

open Matrix BigOperators Complex
open scoped ComplexConjugate

/-! ## 1. Tensor-Power Regularity, Fidelity Strictness, and Catalytic Rate Upper Bounds -/

lemma experiment_dim_pos_of_valid {h d : ℕ} (hh : 0 < h) {X : Experiment h d}
    (hX : IsValidExperiment X) : 0 < d := by
  by_contra hd0
  have hd : d = 0 := Nat.eq_zero_of_not_pos hd0
  subst hd
  have h0 : X ⟨0, hh⟩ = 0 := Matrix.ext fun i => Fin.elim0 i
  have htr := (hX ⟨0, hh⟩).2
  rw [h0, trace_zero] at htr
  exact zero_ne_one htr

lemma isValidExperiment_expTensor {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsValidExperiment X) (hY : IsValidExperiment Y) :
    IsValidExperiment (X ⊗ₑ Y) := by
  intro i
  refine ⟨(hX i).1.matTensor (hY i).1, ?_⟩
  change Matrix.trace (X i ⊗ₘ Y i) = 1
  rw [matTensor_trace, (hX i).2, (hY i).2, mul_one]

lemma isPairwiseNonOrthogonal_expTensor {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsPairwiseNonOrthogonal X) (hY : IsPairwiseNonOrthogonal Y) :
    IsPairwiseNonOrthogonal (X ⊗ₑ Y) := by
  refine ⟨Nat.mul_pos hX.1 hY.1, isValidExperiment_expTensor hX.2.1 hY.2.1, fun i j => ?_⟩
  change 0 < (Matrix.trace ((X i ⊗ₘ Y i) * (X j ⊗ₘ Y j))).re
  rw [matTensor_mul, matTensor_trace,
    trace_mul_psd_eq_ofReal_re (hX.2.1 i).1 (hX.2.1 j).1,
    trace_mul_psd_eq_ofReal_re (hY.2.1 i).1 (hY.2.1 j).1,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (hX.2.2 i j) (hY.2.2 i j)

lemma isValidExperiment_expTensorPow {h d : ℕ} {X : Experiment h d}
    (hX : IsValidExperiment X) (n : ℕ) :
    IsValidExperiment (expTensorPow X n) :=
  fun i => isDensityMatrix_matTensorPow (hX i) n

lemma isPairwiseNonOrthogonal_expTensorPow {h d : ℕ} {X : Experiment h d}
    (hX : IsPairwiseNonOrthogonal X) (n : ℕ) :
    IsPairwiseNonOrthogonal (expTensorPow X n) := by
  refine ⟨Nat.pow_pos hX.1, isValidExperiment_expTensorPow hX.2.1 n, fun i j => ?_⟩
  exact trace_mul_matTensorPow_pos (hX.2.1 i).1 (hX.2.1 j).1 (hX.2.2 i j) n

/-- Tensor-power linearity `g_{X^{⊗ n}}(u, v) = n g_X(u, v)`. -/
theorem spectralLogMoment_expTensorPow {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (n : ℕ) (u v : ℝ) :
    spectralLogMoment (expTensorPow X n) u v = (n : ℝ) * spectralLogMoment X u v :=
  pairLogMoment_matTensorPow (hX 0).1 (hX 1).1 (hX_no.2.2 0 1) n u v

/-- Global nonnegativity and monotonicity over the origin:
    `0 ≤ g_X(0, 0) ≤ g_X(u, v) ≤ g_X(1, 1)` for all `(u, v) ∈ [0, 1]²`. -/
theorem spectralLogMoment_bounds_on_unit_square {d : ℕ} {X : Experiment 2 d}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ spectralLogMoment X 0 0 ∧
    spectralLogMoment X 0 0 ≤ spectralLogMoment X u v ∧
    spectralLogMoment X u v ≤ spectralLogMoment X 1 1 := by
  have hd : 0 < d := hX_no.1
  have hPA := isOrthProj_supportProj (hX 0).1.1
  have hPB := isOrthProj_supportProj (hX 1).1.1
  have hne := (trace_mul_re_pos_iff_supportProj_mul_ne_zero (hX 0).1 (hX 1).1).mp (hX_no.2.2 0 1)
  have hop_pos : 0 < opNorm (supportProj (X 0) * supportProj (X 1)) :=
    opNorm_pos_iff_ne_zero.mpr hne
  have hop_le1 : opNorm (supportProj (X 0) * supportProj (X 1)) ≤ 1 :=
    opNorm_orthProj_mul_le_one hPA hPB
  have hg0_nn : 0 ≤ spectralLogMoment X 0 0 := by
    rw [spectralLogMoment_zero_zero]
    have hlog_np : Real.log (opNorm (supportProj (X 0) * supportProj (X 1))) ≤ 0 := by
      rw [← Real.log_one]; exact Real.log_le_log hop_pos hop_le1
    linarith only [hlog_np]
  have hg0_le : spectralLogMoment X 0 0 ≤ spectralLogMoment X u v := by
    rw [spectralLogMoment_eq_legendre_inf hX hX_no hu0 hu1 hv0 hv1]
    refine le_csInf ⟨_, 0, le_refl 0, 0, le_refl 0, rfl⟩ ?_
    rintro val ⟨x, hx, y, hy, rfl⟩
    have hU := jointExponentPotential_ge_spectralLogMoment_zero_zero hX hX_no hx hy
    have hux : 0 ≤ u * x := mul_nonneg hu0 hx
    have hvy : 0 ≤ v * y := mul_nonneg hv0 hy
    linarith only [hU, hux, hvy]
  have hle_g11 : spectralLogMoment X u v ≤ spectralLogMoment X 1 1 := by
    have h1 := spectralLogMoment_le_add_linear hX hX_no hu0 hu1 hv0 hv1
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    simp only [mul_zero, add_zero] at h1
    rwa [(jointExponentPotential_zero_zero_eq_spectralLogMoment_one_one hX hX_no).1] at h1
  exact ⟨hg0_nn, hg0_le, hle_g11⟩

/-- Strict fidelity inequality for distinct density matrices:
    for density matrices `A, B`, `rootFidelity A B ≤ 1`, and `rootFidelity A B = 1 ↔ A = B`. -/
theorem rootFidelity_eq_one_iff_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    rootFidelity A B = 1 ↔ A = B := by
  constructor
  · intro hfid
    rcases exists_contraction_factors_rootFidelity hA.1 hB.1 with ⟨R, S, hRR_le, hSS_eq, htr_eq⟩
    rw [hfid] at htr_eq
    let Z : Matrix (Fin d) (Fin d) ℂ := R - S
    have htr_RR_le : (Matrix.trace (R * Rᴴ)).re ≤ 1 := by
      have hle := hRR_le.trace_re_le
      rwa [hA.2, Complex.one_re] at hle
    have htr_SS_eq : (Matrix.trace (S * Sᴴ)).re = 1 := by
      rw [hSS_eq, hB.2, Complex.one_re]
    have htr_SR : (Matrix.trace (S * Rᴴ)).re = 1 := by
      rw [Matrix.trace_mul_comm S Rᴴ]
      exact htr_eq
    have htr_RS : (Matrix.trace (R * Sᴴ)).re = 1 := by
      have hc : Matrix.trace ((S * Rᴴ)ᴴ) = star (Matrix.trace (S * Rᴴ)) :=
        Matrix.trace_conjTranspose _
      have hH : (S * Rᴴ)ᴴ = R * Sᴴ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [← hH, hc, Complex.star_def, Complex.conj_re]
      exact htr_SR
    have hZZ_expand : Z * Zᴴ = R * Rᴴ - R * Sᴴ - S * Rᴴ + S * Sᴴ := by
      dsimp [Z]
      rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    have htr_ZZ_le : (Matrix.trace (Z * Zᴴ)).re ≤ 0 := by
      rw [hZZ_expand, trace_add, trace_sub, trace_sub,
        Complex.add_re, Complex.sub_re, Complex.sub_re,
        htr_RS, htr_SR, htr_SS_eq]
      linarith only [htr_RR_le]
    have htr_ZZ_zero : (Matrix.trace (Z * Zᴴ)).re = 0 :=
      le_antisymm htr_ZZ_le (isPSD_mul_conjTranspose Z).trace_re_nonneg
    have hZ0 : Z = 0 := matrix_eq_zero_of_trace_mul_conjTranspose_re_zero htr_ZZ_zero
    have hRS : R = S := sub_eq_zero.mp hZ0
    have hB_le_A : B ≼ₗ A := by
      rw [← hSS_eq, ← hRS]
      exact hRR_le
    have hAB_psd : IsPSD (A - B) := hB_le_A
    have hAB_tr0 : (Matrix.trace (A - B)).re = 0 := by
      rw [trace_sub, hA.2, hB.2, sub_self, Complex.zero_re]
    have hsqAB_H : (psdSqrt (A - B))ᴴ = psdSqrt (A - B) :=
      (isPSD_matPosRpow hAB_psd.1 (1 / 2)).1.eq
    have htr_sqAB : (Matrix.trace (psdSqrt (A - B) * (psdSqrt (A - B))ᴴ)).re = 0 := by
      rw [hsqAB_H, psdSqrt_mul_self hAB_psd, hAB_tr0]
    have hsqAB_zero : psdSqrt (A - B) = 0 :=
      matrix_eq_zero_of_trace_mul_conjTranspose_re_zero htr_sqAB
    have hAB_zero : A - B = 0 := by
      rw [← psdSqrt_mul_self hAB_psd, hsqAB_zero, Matrix.zero_mul]
    exact sub_eq_zero.mp hAB_zero
  · rintro rfl
    rw [rootFidelity_eq_schattenNorm_one hA.1 hA.1, psdSqrt_mul_self hA.1]
    let hAH := hA.1.1
    let U : Matrix (Fin d) (Fin d) ℂ := hAH.eigenvectorUnitary
    have hU : Uᴴ * U = 1 := unitary_conjTranspose_mul hAH.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hAH.eigenvectorUnitary
    have hspec := isHermitian_spectral_eq hAH
    have hAA_diag : A * Aᴴ =
        U * Matrix.diagonal (fun i => ((hAH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hAH.eq]
      conv_lhs => rw [hspec]
      change (U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ)) * Uᴴ) = _
      rw [conj_unitary_diag_mul hU]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
    rw [schattenNormPow_eq_of_unitary_diag A hU hUU (fun i => hAH.eigenvalues i ^ 2)
      (fun i => sq_nonneg _) hAA_diag 1]
    have hsum_ev : ∑ i : Fin d, (hAH.eigenvalues i ^ 2) ^ ((1 : ℝ) / 2) =
        ∑ i : Fin d, hAH.eigenvalues i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (hA.1.eigenvalues_nonneg i)]
    rw [hsum_ev]
    have htr_sum : ∑ i : Fin d, hAH.eigenvalues i = (Matrix.trace A).re := by
      conv_rhs => rw [hspec]
      rw [Matrix.trace_mul_cycle U _ Uᴴ, hU, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag]
    rw [htr_sum, hA.2, Complex.one_re]

lemma spectralLogMoment_one_one_pos_of_ne {d : ℕ} {Y : Experiment 2 d}
    (hY : IsValidExperiment Y) (hY_no : IsPairwiseNonOrthogonal Y)
    (hne : Y 0 ≠ Y 1) :
    0 < spectralLogMoment Y 1 1 := by
  rw [spectralLogMoment_one_one hY]
  have hpos : 0 < rootFidelity (Y 0) (Y 1) :=
    rootFidelity_pos_of_trace_mul_pos (hY 0).1 (hY 1).1 (hY_no.2.2 0 1)
  have hle1 : rootFidelity (Y 0) (Y 1) ≤ 1 := by
    have h1 := rootFidelity_le_sqrt_trace_mul (hY 0).1 (hY 1).1
    -- More directly: `U_{Y, 1}(0, 0) = -2 log F(Y 0, Y 1) ≥ 0` or `blockMaxRootFidelity ≤ 1`!
    have hfeas : JointExponentFeasible 1 (Y 0) (Y 1) 0 0 (Y 0) (Y 1) := by
      refine ⟨(hY 0).1, (hY 1).1, ?_, ?_, ?_, ?_⟩
      · simp only [Nat.cast_one, one_mul, Real.exp_zero, Complex.ofReal_one, one_smul]
        exact LoewnerLE.refl _
      · simp only [Nat.cast_one, one_mul, Real.exp_zero, Complex.ofReal_one, one_smul]
        exact LoewnerLE.refl _
      · rw [(hY 0).2, Complex.one_re]
      · rw [(hY 1).2, Complex.one_re]
    exact le_trans (le_blockMaxRootFidelity hfeas)
      (blockMaxRootFidelity_le_one 1 (hY 0).1 (hY 1).1 0 0)
  have hne1 : rootFidelity (Y 0) (Y 1) ≠ 1 :=
    fun h1 => hne ((rootFidelity_eq_one_iff_eq (hY 0) (hY 1)).mp h1)
  have hlt1 : rootFidelity (Y 0) (Y 1) < 1 := lt_of_le_of_ne hle1 hne1
  have hlog_neg : Real.log (rootFidelity (Y 0) (Y 1)) < 0 := Real.log_neg hpos hlt1
  linarith only [hlog_neg]

/-- Set of spectral log-moment ratios `g_X(u, v) / g_Y(u, v)` over `(u, v) ∈ [0, 1]²`
    where `g_Y(u, v) > 0`. -/
def spectralRatioSet {d₁ d₂ : ℕ} (X : Experiment 2 d₁) (Y : Experiment 2 d₂) : Set ℝ :=
  { q : ℝ | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      0 < spectralLogMoment Y u v ∧ q = spectralLogMoment X u v / spectralLogMoment Y u v }

/-- Optimal spectral rate functional
    `R_*(X, Y) = inf_{0 ≤ u, v ≤ 1, g_Y(u, v) > 0} g_X(u, v) / g_Y(u, v)`. -/
def optimalSpectralRate {d₁ d₂ : ℕ}
    (X : Experiment 2 d₁) (Y : Experiment 2 d₂) : ℝ :=
  sInf (spectralRatioSet X Y)

lemma spectralRatioSet_nonempty_and_bddBelow {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (hY : IsValidExperiment Y) (hY_no : IsPairwiseNonOrthogonal Y)
    (hY_ne : Y 0 ≠ Y 1) :
    (spectralRatioSet X Y).Nonempty ∧ BddBelow (spectralRatioSet X Y) := by
  refine ⟨?_, ?_⟩
  · refine ⟨spectralLogMoment X 1 1 / spectralLogMoment Y 1 1,
      1, ⟨zero_le_one, le_refl 1⟩, 1, ⟨zero_le_one, le_refl 1⟩,
      spectralLogMoment_one_one_pos_of_ne hY hY_no hY_ne, rfl⟩
  · refine ⟨0, ?_⟩
    rintro q ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, hgY_pos, rfl⟩
    have hb := spectralLogMoment_bounds_on_unit_square hX hX_no hu0 hu1 hv0 hv1
    exact div_nonneg (le_trans hb.1 hb.2.1) (le_of_lt hgY_pos)

/-- If `X` has zero support intersection (`g_X(0, 0) > 0`) and `Y 0 ≠ Y 1`, then
    `0 < R_*(X, Y)` and `R_*(X, Y) * g_Y(u, v) ≤ g_X(u, v)` for all `(u, v) ∈ [0, 1]²`. -/
theorem optimalSpectralRate_pos_and_pointwise_le {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX : IsValidExperiment X) (hX_no : IsPairwiseNonOrthogonal X)
    (hY : IsValidExperiment Y) (hY_no : IsPairwiseNonOrthogonal Y)
    (hY_ne : Y 0 ≠ Y 1)
    (hX_zero_inter : 0 < spectralLogMoment X 0 0) :
    0 < optimalSpectralRate X Y ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      optimalSpectralRate X Y * spectralLogMoment Y u v ≤ spectralLogMoment X u v := by
  rcases spectralRatioSet_nonempty_and_bddBelow hX hX_no hY hY_no hY_ne with ⟨hne, hbdd⟩
  have hgY11_pos : 0 < spectralLogMoment Y 1 1 :=
    spectralLogMoment_one_one_pos_of_ne hY hY_no hY_ne
  have hlow_pos : 0 < spectralLogMoment X 0 0 / spectralLogMoment Y 1 1 :=
    div_pos hX_zero_inter hgY11_pos
  have hR_ge : spectralLogMoment X 0 0 / spectralLogMoment Y 1 1 ≤ optimalSpectralRate X Y := by
    refine le_csInf hne ?_
    rintro q ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, hgY_pos, rfl⟩
    have hbX := spectralLogMoment_bounds_on_unit_square hX hX_no hu0 hu1 hv0 hv1
    have hbY := spectralLogMoment_bounds_on_unit_square hY hY_no hu0 hu1 hv0 hv1
    calc
      spectralLogMoment X 0 0 / spectralLogMoment Y 1 1
          ≤ spectralLogMoment X 0 0 / spectralLogMoment Y u v := by
            rw [div_le_div_iff₀ hgY11_pos hgY_pos]
            nlinarith only [hX_zero_inter, hbY.2.2]
      _ ≤ spectralLogMoment X u v / spectralLogMoment Y u v :=
            div_le_div_of_nonneg_right hbX.2.1 (le_of_lt hgY_pos)
  refine ⟨lt_of_lt_of_le hlow_pos hR_ge, ?_⟩
  intro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩
  have hbX := spectralLogMoment_bounds_on_unit_square hX hX_no hu0 hu1 hv0 hv1
  have hbY := spectralLogMoment_bounds_on_unit_square hY hY_no hu0 hu1 hv0 hv1
  have hgY_nn : 0 ≤ spectralLogMoment Y u v := le_trans hbY.1 hbY.2.1
  by_cases hgY0 : spectralLogMoment Y u v = 0
  · rw [hgY0, mul_zero]
    exact le_trans (le_of_lt hX_zero_inter) hbX.2.1
  · have hgY_pos : 0 < spectralLogMoment Y u v := lt_of_le_of_ne hgY_nn (Ne.symm hgY0)
    have hR_le : optimalSpectralRate X Y ≤
        spectralLogMoment X u v / spectralLogMoment Y u v :=
      csInf_le hbdd ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, hgY_pos, rfl⟩
    exact (le_div_iff₀ hgY_pos).mp hR_le

/-- **Pointwise Catalytic Cancellation Theorem for Two-Parameter Spectral Log-Moments**:
    if `(X^{⊗ n} ⊗ C) → (Y^{⊗ m} ⊗ C)` via a common `CPTPMap` for any finite-dimensional
    pairwise non-orthogonal catalyst `C`, then `m g_Y(u, v) ≤ n g_X(u, v)` for all
    `(u, v) ∈ [0, 1]²`. -/
theorem catalytic_spectralLogMoment_cancellation {d₁ d₂ d_c : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {C : Experiment 2 d_c}
    (hX_no : IsPairwiseNonOrthogonal X)
    (hY_no : IsPairwiseNonOrthogonal Y)
    (hC_no : IsPairwiseNonOrthogonal C)
    (n m : ℕ)
    (hconv : CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) C)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (m : ℝ) * spectralLogMoment Y u v ≤ (n : ℝ) * spectralLogMoment X u v := by
  rcases hconv with ⟨Φ, hΦ⟩
  have hXn_no := isPairwiseNonOrthogonal_expTensorPow hX_no n
  have hYm_no := isPairwiseNonOrthogonal_expTensorPow hY_no m
  have hLHS_no := isPairwiseNonOrthogonal_expTensor hXn_no hC_no
  have hRHS_no := isPairwiseNonOrthogonal_expTensor hYm_no hC_no
  have hmono := spectralLogMoment_le_of_cptp
    hLHS_no.2.1 hLHS_no hRHS_no.2.1 hRHS_no Φ hΦ hu0 hu1 hv0 hv1
  rw [spectralLogMoment_expTensor hXn_no.2.1 hXn_no hC_no.2.1 hC_no u v,
      spectralLogMoment_expTensor hYm_no.2.1 hYm_no hC_no.2.1 hC_no u v,
      spectralLogMoment_expTensorPow hX_no.2.1 hX_no n u v,
      spectralLogMoment_expTensorPow hY_no.2.1 hY_no m u v] at hmono
  linarith only [hmono]

/-- **Finite-Block Catalytic Rate Upper Bound**:
    for `n ≥ 1` and `Y 0 ≠ Y 1`, any exact catalytic block conversion
    `(X^{⊗ n} ⊗ C) → (Y^{⊗ m} ⊗ C)` forces `m / n ≤ R_*(X, Y)`. -/
theorem catalytic_block_rate_le_optimalSpectralRate {d₁ d₂ d_c : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {C : Experiment 2 d_c}
    (hX_no : IsPairwiseNonOrthogonal X)
    (hY_no : IsPairwiseNonOrthogonal Y)
    (hY_ne : Y 0 ≠ Y 1)
    (hC_no : IsPairwiseNonOrthogonal C)
    {n m : ℕ} (hn : 1 ≤ n)
    (hconv : CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y m) C) :
    (m : ℝ) / (n : ℝ) ≤ optimalSpectralRate X Y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rcases spectralRatioSet_nonempty_and_bddBelow hX_no.2.1 hX_no hY_no.2.1 hY_no hY_ne with
    ⟨hne, _⟩
  refine le_csInf hne ?_
  rintro q ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, hgY_pos, rfl⟩
  have hcancel := catalytic_spectralLogMoment_cancellation hX_no hY_no hC_no n m hconv
    hu0 hu1 hv0 hv1
  rw [div_le_div_iff₀ hn_pos hgY_pos]
  nlinarith only [hcancel]

/-- **Single-Shot Catalytic and Equal-Block Obstruction Corollary**:
    if `g_X(u, v) < g_Y(u, v)` at any `(u, v) ∈ [0, 1]²`, then neither single-shot catalytic
    conversion `CatalyticConvertible X Y` nor `N`-block unassisted conversion
    `ExactConvertible (expTensorPow X N) (expTensorPow Y N)` (`N ≥ 1`) is possible. -/
theorem impossibility_of_strict_reverse_spectralLogMoment {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX_no : IsPairwiseNonOrthogonal X)
    (hY_no : IsPairwiseNonOrthogonal Y)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hrev : spectralLogMoment X u v < spectralLogMoment Y u v) :
    ¬ CatalyticConvertible X Y ∧
    ∀ N : ℕ, 1 ≤ N → ¬ ExactConvertible (expTensorPow X N) (expTensorPow Y N) := by
  constructor
  · rintro ⟨d_c, C, hC_no, Φ, hΦ⟩
    have hL := isPairwiseNonOrthogonal_expTensor hX_no hC_no
    have hR := isPairwiseNonOrthogonal_expTensor hY_no hC_no
    have hmono := spectralLogMoment_le_of_cptp hL.2.1 hL hR.2.1 hR Φ hΦ hu0 hu1 hv0 hv1
    rw [spectralLogMoment_expTensor hX_no.2.1 hX_no hC_no.2.1 hC_no u v,
        spectralLogMoment_expTensor hY_no.2.1 hY_no hC_no.2.1 hC_no u v] at hmono
    linarith only [hmono, hrev]
  · intro N hN hexact
    rcases hexact with ⟨Φ, hΦ⟩
    have hXN := isPairwiseNonOrthogonal_expTensorPow hX_no N
    have hYN := isPairwiseNonOrthogonal_expTensorPow hY_no N
    have hmono := spectralLogMoment_le_of_cptp hXN.2.1 hXN hYN.2.1 hYN Φ hΦ hu0 hu1 hv0 hv1
    rw [spectralLogMoment_expTensorPow hX_no.2.1 hX_no N u v,
        spectralLogMoment_expTensorPow hY_no.2.1 hY_no N u v] at hmono
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    nlinarith only [hmono, hrev, hN_pos]

private lemma mat_sum_apply {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Matrix.add_apply, ih, Finset.sum_insert ha]

/-- Trace-discarding `CPTPMap D 1` mapping every trace-one matrix to `(1 : Matrix (Fin 1) (Fin 1) ℂ)`. -/
def discardToUnitCPTP (D : ℕ) : CPTPMap D 1 where
  r := D
  K := fun k => Matrix.of fun _ j => if j = k then 1 else 0
  trace_preserving := by
    ext i j
    rw [mat_sum_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]

lemma discardToUnitCPTP_apply_of_trace_one {D : ℕ} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (htr : Matrix.trace ρ = 1) :
    (discardToUnitCPTP D).apply ρ = 1 := by
  ext a b
  fin_cases a; fin_cases b
  unfold CPTPMap.apply discardToUnitCPTP
  dsimp only
  rw [mat_sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply_eq]
  have hsum : (∑ k : Fin D, ∑ x : Fin D,
      (∑ x_1 : Fin D, (if x_1 = k then (1 : ℂ) else 0) * ρ x_1 x) *
        star (if x = k then (1 : ℂ) else 0)) =
      ∑ k : Fin D, ρ k k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro l _ hlk; simp [hlk]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hsum]
  exact htr

/-- Achievable asymptotic exact conversion rate `r ≥ 0`: for all sufficiently large `n`,
    `X^{⊗ n} → Y^{⊗ ⌊r n⌋}` via a common `CPTPMap`. -/
def AchievableExactRate {d₁ d₂ : ℕ} (X : Experiment 2 d₁) (Y : Experiment 2 d₂) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ExactConvertible (expTensorPow X n) (expTensorPow Y (Nat.floor (r * (n : ℝ))))

/-- Achievable asymptotic catalytic conversion rate `r ≥ 0`: for all sufficiently large `n`,
    there exists a finite-dimensional pairwise non-orthogonal catalyst `C_n` (whose dimension
    and states may vary arbitrarily with `n`) such that `(X^{⊗ n} ⊗ C_n) → (Y^{⊗ ⌊r n⌋} ⊗ C_n)`. -/
def AchievableCatalyticRate {d₁ d₂ : ℕ}
    (X : Experiment 2 d₁) (Y : Experiment 2 d₂) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (d_c : ℕ) (C : Experiment 2 d_c),
      IsPairwiseNonOrthogonal C ∧
      CatalyticConvertibleWith (expTensorPow X n) (expTensorPow Y (Nat.floor (r * (n : ℝ)))) C

/-- Asymptotic exact conversion rate `R(X, Y) = sup { r ≥ 0 | AchievableExactRate X Y r }`. -/
def asymptoticExactRate {d₁ d₂ : ℕ}
    (X : Experiment 2 d₁) (Y : Experiment 2 d₂) : ℝ :=
  sSup { r : ℝ | AchievableExactRate X Y r }

/-- Asymptotic catalytic conversion rate `R_cat(X, Y) = sup { r ≥ 0 | AchievableCatalyticRate X Y r }`. -/
def asymptoticCatalyticRate {d₁ d₂ : ℕ}
    (X : Experiment 2 d₁) (Y : Experiment 2 d₂) : ℝ :=
  sSup { r : ℝ | AchievableCatalyticRate X Y r }

lemma achievableExactRate_zero {d₁ d₂ : ℕ} {X : Experiment 2 d₁} (hX : IsValidExperiment X)
    (Y : Experiment 2 d₂) :
    AchievableExactRate X Y 0 := by
  refine ⟨le_refl 0, 1, fun n _ => ?_⟩
  have hfl0 : Nat.floor ((0 : ℝ) * (n : ℝ)) = 0 := by simp
  rw [hfl0]
  refine ⟨discardToUnitCPTP (d₁ ^ n), fun i => ?_⟩
  exact discardToUnitCPTP_apply_of_trace_one (isDensityMatrix_matTensorPow (hX i) n).2

lemma achievableExactRate_imp_catalytic {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂} {r : ℝ}
    (hr : AchievableExactRate X Y r) :
    AchievableCatalyticRate X Y r := by
  rcases hr with ⟨hr0, N₀, hN₀⟩
  refine ⟨hr0, N₀, fun n hn => ?_⟩
  let C₁ : Experiment 2 1 := fun _ => 1
  have hC₁_valid : IsValidExperiment C₁ := by
    intro _
    refine ⟨isPSD_one 1, ?_⟩
    simp [C₁, Matrix.trace_one]
  have hC₁_no : IsPairwiseNonOrthogonal C₁ := by
    refine ⟨Nat.zero_lt_one, hC₁_valid, fun _ _ => ?_⟩
    simp [C₁, Matrix.trace_one]
  exact ⟨1, C₁, hC₁_no, (hN₀ n hn).tensor (ExactConvertible.refl C₁)⟩

/-- **Universal Asymptotic Rate Upper Bound Theorem (`0 ≤ R(X, Y) ≤ R_cat(X, Y) ≤ R_*(X, Y)`)**. -/
theorem asymptotic_exact_and_catalytic_rate_le_optimalSpectralRate {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX_no : IsPairwiseNonOrthogonal X)
    (hY_no : IsPairwiseNonOrthogonal Y)
    (hY_ne : Y 0 ≠ Y 1) :
    0 ≤ asymptoticExactRate X Y ∧
    asymptoticExactRate X Y ≤ asymptoticCatalyticRate X Y ∧
    asymptoticCatalyticRate X Y ≤ optimalSpectralRate X Y := by
  have hcat_le : ∀ r : ℝ, AchievableCatalyticRate X Y r → r ≤ optimalSpectralRate X Y := by
    intro r ⟨hr0, N₀, hN₀⟩
    by_contra hnot
    let ε : ℝ := r - optimalSpectralRate X Y
    have hε_pos : 0 < ε := sub_pos.mpr (not_le.mp hnot)
    let n : ℕ := max (max N₀ 1) (Nat.ceil (2 / ε) + 1)
    have hn_ge_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn_ge1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn_ge1)
    rcases hN₀ n hn_ge_N₀ with ⟨d_c, C, hC_no, hconv⟩
    have hblock := catalytic_block_rate_le_optimalSpectralRate hX_no hY_no hY_ne hC_no hn_ge1 hconv
    have hfl_gt : r * (n : ℝ) - 1 < (Nat.floor (r * (n : ℝ)) : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (r * (n : ℝ)))
    have hdiv_gt : r - 1 / (n : ℝ) < (Nat.floor (r * (n : ℝ)) : ℝ) / (n : ℝ) := by
      have h1 := (div_lt_div_iff_of_pos_right hn_pos).mpr hfl_gt
      have h2 : (r * (n : ℝ) - 1) / (n : ℝ) = r - 1 / (n : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hn_pos)]
      rwa [h2] at h1
    have h1n_lt : 1 / (n : ℝ) < ε / 2 := by
      have hgt : 2 / ε < (n : ℝ) := by
        have hc : (Nat.ceil (2 / ε) : ℝ) < (n : ℝ) := by
          have hn2 : Nat.ceil (2 / ε) + 1 ≤ n := le_max_right _ _
          exact_mod_cast hn2
        exact lt_of_le_of_lt (Nat.le_ceil _) hc
      rw [div_lt_iff₀ hn_pos]
      have h1 := (div_lt_iff₀ hε_pos).mp hgt
      nlinarith only [h1]
    dsimp [ε] at hε_pos
    linarith only [hblock, hdiv_gt, h1n_lt, hε_pos]
  have hzero_ex : AchievableExactRate X Y 0 := achievableExactRate_zero hX_no.2.1 Y
  have hzero_cat : AchievableCatalyticRate X Y 0 := achievableExactRate_imp_catalytic hzero_ex
  have hbdd_cat : BddAbove { r : ℝ | AchievableCatalyticRate X Y r } :=
    ⟨optimalSpectralRate X Y, fun r hr => hcat_le r hr⟩
  have hbdd_ex : BddAbove { r : ℝ | AchievableExactRate X Y r } :=
    ⟨optimalSpectralRate X Y, fun r hr => hcat_le r (achievableExactRate_imp_catalytic hr)⟩
  refine ⟨le_csSup hbdd_ex hzero_ex, ?_, ?_⟩
  · refine csSup_le ⟨0, hzero_ex⟩ fun r hr => ?_
    exact le_csSup hbdd_cat (achievableExactRate_imp_catalytic hr)
  · exact csSup_le ⟨0, hzero_cat⟩ fun r hr => hcat_le r hr

/-! ## 2. Zero-Intersection Strict Joint-Exponent Slack Transfer Theorem (Equation (2)) -/

/-- **Zero-Intersection Strict Joint-Exponent Slack Transfer Theorem**:
    Suppose `X` has zero support intersection (`g_X(0, 0) > 0`) and `R_* > 0` satisfies
    `R_* * g_Y(u, v) ≤ g_X(u, v)` for all `(u, v) ∈ [0, 1]²`.
    Then for every strictly suboptimal rate `0 < r < R_*`, setting
    `Δ := (1 - r / R_*) * g_X(0, 0) > 0`, one has for ALL `x ≥ 0, y ≥ 0`:
    `U_X(x, y) ≥ r * U_Y(x / r, y / r) + Δ`. -/
theorem zeroInter_jointExponent_strict_slack_transfer {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX_no : IsPairwiseNonOrthogonal X)
    (hY_no : IsPairwiseNonOrthogonal Y)
    (hX_zero_inter : 0 < spectralLogMoment X 0 0)
    {R_star : ℝ} (hR_pos : 0 < R_star)
    (hdom : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      R_star * spectralLogMoment Y u v ≤ spectralLogMoment X u v)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < R_star) :
    0 < (1 - r / R_star) * spectralLogMoment X 0 0 ∧
    ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      r * jointExponentPotential Y (x / r) (y / r) +
        (1 - r / R_star) * spectralLogMoment X 0 0 ≤
      jointExponentPotential X x y := by
  have hrR_pos : 0 < r / R_star := div_pos hr_pos hR_pos
  have hrR_lt1 : r / R_star < 1 := (div_lt_one hR_pos).mpr hr_lt
  have h1_sub_pos : 0 < 1 - r / R_star := sub_pos.mpr hrR_lt1
  let Δ : ℝ := (1 - r / R_star) * spectralLogMoment X 0 0
  have hΔ_pos : 0 < Δ := mul_pos h1_sub_pos hX_zero_inter
  refine ⟨hΔ_pos, ?_⟩
  intro x y hx hy
  have hxr_nn : 0 ≤ x / r := div_nonneg hx (le_of_lt hr_pos)
  have hyr_nn : 0 ≤ y / r := div_nonneg hy (le_of_lt hr_pos)
  rcases (jointExponentPotential_eq_legendre_sup_and_attained hY_no.2.1 hY_no hxr_nn hyr_nn).1 with
    ⟨u, ⟨hu0, hu1⟩, v, ⟨hv0, hv1⟩, hUY_eq⟩
  have hrUY : r * jointExponentPotential Y (x / r) (y / r) =
      r * spectralLogMoment Y u v - u * x - v * y := by
    rw [hUY_eq]
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hr_ne]
  have hgX_ge_R : R_star * spectralLogMoment Y u v ≤ spectralLogMoment X u v :=
    hdom u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩
  have hgX_ge_0 : spectralLogMoment X 0 0 ≤ spectralLogMoment X u v :=
    (spectralLogMoment_bounds_on_unit_square hX_no.2.1 hX_no hu0 hu1 hv0 hv1).2.1
  have hgX_split : r * spectralLogMoment Y u v + Δ ≤ spectralLogMoment X u v := by
    have hm1 : (r / R_star) * (R_star * spectralLogMoment Y u v) ≤
        (r / R_star) * spectralLogMoment X u v :=
      mul_le_mul_of_nonneg_left hgX_ge_R (le_of_lt hrR_pos)
    have hm1_simp : (r / R_star) * (R_star * spectralLogMoment Y u v) =
        r * spectralLogMoment Y u v := by
      field_simp [ne_of_gt hR_pos]
    rw [hm1_simp] at hm1
    have hm2 : (1 - r / R_star) * spectralLogMoment X 0 0 ≤
        (1 - r / R_star) * spectralLogMoment X u v :=
      mul_le_mul_of_nonneg_left hgX_ge_0 (le_of_lt h1_sub_pos)
    have hsum_id : (r / R_star) * spectralLogMoment X u v +
        (1 - r / R_star) * spectralLogMoment X u v = spectralLogMoment X u v := by ring
    dsimp [Δ]
    linarith only [hm1, hm2, hsum_id]
  have hUX_ge := spectralLogMoment_le_add_linear hX_no.2.1 hX_no hu0 hu1 hv0 hv1 hx hy
  linarith only [hrUY, hgX_split, hUX_ge]

/-- Specialization of `zeroInter_jointExponent_strict_slack_transfer` to `R_* = optimalSpectralRate X Y`
    directly under the geometric zero-support-intersection hypothesis
    `range(Π_{X_0}) ∩ range(Π_{X_1}) = {0}` and `Y 0 ≠ Y 1`. -/
theorem zeroInter_optimalRate_jointExponent_slack_transfer {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX_no : IsPairwiseNonOrthogonal X)
    (hY_no : IsPairwiseNonOrthogonal Y)
    (hY_ne : Y 0 ≠ Y 1)
    (hzero_subspace :
      (LinearMap.range (Matrix.toLin' (supportProj (X 0)))) ⊓
        (LinearMap.range (Matrix.toLin' (supportProj (X 1)))) = ⊥)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < optimalSpectralRate X Y) :
    0 < optimalSpectralRate X Y ∧
    0 < (1 - r / optimalSpectralRate X Y) * spectralLogMoment X 0 0 ∧
    ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      r * jointExponentPotential Y (x / r) (y / r) +
        (1 - r / optimalSpectralRate X Y) * spectralLogMoment X 0 0 ≤
      jointExponentPotential X x y := by
  have hPA := isOrthProj_supportProj (hX_no.2.1 0).1.1
  have hPB := isOrthProj_supportProj (hX_no.2.1 1).1.1
  have hne := (trace_mul_re_pos_iff_supportProj_mul_ne_zero
    (hX_no.2.1 0).1 (hX_no.2.1 1).1).mp (hX_no.2.2 0 1)
  have hg0_pos : 0 < spectralLogMoment X 0 0 := by
    rw [spectralLogMoment_zero_zero]
    have hcrit := orthProj_zero_intersection_iff hPA hPB hne
    exact hcrit.2.mp (hcrit.1.mp hzero_subspace)
  rcases optimalSpectralRate_pos_and_pointwise_le hX_no.2.1 hX_no hY_no.2.1 hY_no hY_ne hg0_pos with
    ⟨hR_pos, hdom⟩
  have hslack := zeroInter_jointExponent_strict_slack_transfer
    hX_no hY_no hg0_pos hR_pos hdom hr_pos hr_lt
  exact ⟨hR_pos, hslack.1, hslack.2⟩

/-! ## 3. Universal `N`-Block-to-Single-Copy Cyclic-Shift Physical Catalyst `CPTPMap` -/

/-! ### 3A. Canonical Tensor-Factor Permutation Channels and Dimension Casts -/

/-- Dimension-equality unitary `CPTPMap n₁ n₂` induced by `h : n₁ = n₂`. -/
def castDimCPTP {n₁ n₂ : ℕ} (h : n₁ = n₂) : CPTPMap n₁ n₂ :=
  permCPTP (finCongr h)

lemma castDimCPTP_apply_eq {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (M₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (M₂ : Matrix (Fin n₂) (Fin n₂) ℂ)
    (hM : ∀ i j : Fin n₂, M₁ (Fin.cast h.symm i) (Fin.cast h.symm j) = M₂ i j) :
    (castDimCPTP h).apply M₁ = M₂ := by
  ext i j
  unfold castDimCPTP
  rw [permCPTP_apply_entry]
  exact hM i j

/-- Equivalence `Fin (dA * 1) ≃ Fin dA` eliminating a right `1`-dimensional tensor factor. -/
def matTensorOneRightEquiv (dA : ℕ) : Fin (dA * 1) ≃ Fin dA :=
  finProdFinEquiv.symm.trans ((Equiv.prodUnique (Fin dA) (Fin 1)).trans (Equiv.refl _))

lemma permCPTP_matTensorOneRightEquiv_apply {dA : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ) :
    (permCPTP (matTensorOneRightEquiv dA)).apply
      (A ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = A := by
  ext i j
  rw [permCPTP_apply_entry]
  have hi : (matTensorOneRightEquiv dA).symm i = finProdFinEquiv (i, 0) := rfl
  have hj : (matTensorOneRightEquiv dA).symm j = finProdFinEquiv (j, 0) := rfl
  rw [hi, hj, matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

lemma permCPTP_matTensorOneRightEquiv_symm_apply {dA : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ) :
    (permCPTP (matTensorOneRightEquiv dA).symm).apply A =
      A ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  conv_lhs => rw [← permCPTP_matTensorOneRightEquiv_apply A]
  exact permCPTP_round_trip (matTensorOneRightEquiv dA) _

/-- Equivalence `Fin (1 * dB) ≃ Fin dB` eliminating a left `1`-dimensional tensor factor. -/
def matTensorOneLeftEquiv (dB : ℕ) : Fin (1 * dB) ≃ Fin dB :=
  finProdFinEquiv.symm.trans (Equiv.uniqueProd (Fin dB) (Fin 1))

lemma permCPTP_matTensorOneLeftEquiv_apply {dB : ℕ} (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (permCPTP (matTensorOneLeftEquiv dB)).apply
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ B) = B := by
  ext i j
  rw [permCPTP_apply_entry]
  have hi : (matTensorOneLeftEquiv dB).symm i = finProdFinEquiv (0, i) := rfl
  have hj : (matTensorOneLeftEquiv dB).symm j = finProdFinEquiv (0, j) := rfl
  rw [hi, hj, matTensor_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp

lemma permCPTP_matTensorOneLeftEquiv_symm_apply {dB : ℕ} (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (permCPTP (matTensorOneLeftEquiv dB).symm).apply B =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ B := by
  conv_lhs => rw [← permCPTP_matTensorOneLeftEquiv_apply B]
  exact permCPTP_round_trip (matTensorOneLeftEquiv dB) _

/-- Tensor-factor swap equivalence `Fin (dA * dB) ≃ Fin (dB * dA)`. -/
def matTensorCommEquiv (dA dB : ℕ) : Fin (dA * dB) ≃ Fin (dB * dA) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin dA) (Fin dB)).trans finProdFinEquiv)

lemma permCPTP_matTensorCommEquiv_apply {dA dB : ℕ}
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ) :
    (permCPTP (matTensorCommEquiv dA dB)).apply (A ⊗ₘ B) = B ⊗ₘ A := by
  ext p q
  rw [permCPTP_apply_entry]
  let p' := finProdFinEquiv.symm p
  let q' := finProdFinEquiv.symm q
  have hp : p = finProdFinEquiv p' := (finProdFinEquiv.apply_symm_apply p).symm
  have hq : q = finProdFinEquiv q' := (finProdFinEquiv.apply_symm_apply q).symm
  have hsp : (matTensorCommEquiv dA dB).symm p = finProdFinEquiv (p'.2, p'.1) := by
    rw [hp]; simp [matTensorCommEquiv, Prod.swap]
  have hsq : (matTensorCommEquiv dA dB).symm q = finProdFinEquiv (q'.2, q'.1) := by
    rw [hq]; simp [matTensorCommEquiv, Prod.swap]
  rw [hsp, hsq, hp, hq, matTensor_apply, matTensor_apply]
  simp [mul_comm]

/-- Four-factor cyclic rearrangement equivalence
    `Fin (dA * (dB * (dC * dE))) ≃ Fin (dE * ((dB * dA) * dC))`
    mapping `A ⊗ₘ (B ⊗ₘ (C ⊗ₘ E))` to `E ⊗ₘ ((B ⊗ₘ A) ⊗ₘ C)`. -/
def fourFactorShiftEquiv (dA dB dC dE : ℕ) :
    Fin (dA * (dB * (dC * dE))) ≃ Fin (dE * ((dB * dA) * dC)) :=
  let eL : Fin (dA * (dB * (dC * dE))) ≃ Fin dA × (Fin dB × (Fin dC × Fin dE)) :=
    finProdFinEquiv.symm.trans
      ((Equiv.refl (Fin dA)).prodCongr
        (finProdFinEquiv.symm.trans
          ((Equiv.refl (Fin dB)).prodCongr finProdFinEquiv.symm)))
  let eMid : Fin dA × (Fin dB × (Fin dC × Fin dE)) ≃
      Fin dE × ((Fin dB × Fin dA) × Fin dC) :=
    { toFun := fun ⟨a, ⟨b, ⟨c, e⟩⟩⟩ => ⟨e, ⟨⟨b, a⟩, c⟩⟩
      invFun := fun ⟨e, ⟨⟨b, a⟩, c⟩⟩ => ⟨a, ⟨b, ⟨c, e⟩⟩⟩
      left_inv := fun ⟨_, ⟨_, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  let eR : Fin dE × ((Fin dB × Fin dA) × Fin dC) ≃ Fin (dE * ((dB * dA) * dC)) :=
    ((Equiv.refl (Fin dE)).prodCongr
      ((finProdFinEquiv.prodCongr (Equiv.refl (Fin dC))).trans finProdFinEquiv)).trans
      finProdFinEquiv
  eL.trans (eMid.trans eR)

lemma permCPTP_fourFactorShiftEquiv_apply {dA dB dC dE : ℕ}
    (A : Matrix (Fin dA) (Fin dA) ℂ) (B : Matrix (Fin dB) (Fin dB) ℂ)
    (C : Matrix (Fin dC) (Fin dC) ℂ) (E : Matrix (Fin dE) (Fin dE) ℂ) :
    (permCPTP (fourFactorShiftEquiv dA dB dC dE)).apply
      (A ⊗ₘ (B ⊗ₘ (C ⊗ₘ E))) = E ⊗ₘ ((B ⊗ₘ A) ⊗ₘ C) := by
  let eR : Fin dE × ((Fin dB × Fin dA) × Fin dC) ≃ Fin (dE * ((dB * dA) * dC)) :=
    ((Equiv.refl (Fin dE)).prodCongr
      ((finProdFinEquiv.prodCongr (Equiv.refl (Fin dC))).trans finProdFinEquiv)).trans
      finProdFinEquiv
  ext p q
  rw [permCPTP_apply_entry]
  rcases eR.surjective p with ⟨⟨e₁, ⟨⟨b₁, a₁⟩, c₁⟩⟩, rfl⟩
  rcases eR.surjective q with ⟨⟨e₂, ⟨⟨b₂, a₂⟩, c₂⟩⟩, rfl⟩
  have hsp : (fourFactorShiftEquiv dA dB dC dE).symm (eR ⟨e₁, ⟨⟨b₁, a₁⟩, c₁⟩⟩) =
      finProdFinEquiv (a₁, finProdFinEquiv (b₁, finProdFinEquiv (c₁, e₁))) := by
    simp [fourFactorShiftEquiv, eR]
  have hsq : (fourFactorShiftEquiv dA dB dC dE).symm (eR ⟨e₂, ⟨⟨b₂, a₂⟩, c₂⟩⟩) =
      finProdFinEquiv (a₂, finProdFinEquiv (b₂, finProdFinEquiv (c₂, e₂))) := by
    simp [fourFactorShiftEquiv, eR]
  have hrp : eR ⟨e₁, ⟨⟨b₁, a₁⟩, c₁⟩⟩ =
      finProdFinEquiv (e₁, finProdFinEquiv (finProdFinEquiv (b₁, a₁), c₁)) := rfl
  have hrq : eR ⟨e₂, ⟨⟨b₂, a₂⟩, c₂⟩⟩ =
      finProdFinEquiv (e₂, finProdFinEquiv (finProdFinEquiv (b₂, a₂), c₂)) := rfl
  rw [hsp, hsq, hrp, hrq]
  simp only [matTensor_apply, Equiv.symm_apply_apply]
  ring

/-! ### 3B. Exact Finite Direct-Sum Block Isometries and Block-Routed `CPTPMap` -/

/-- Canonical index equivalence `(Σ j : Fin N, Fin (D j)) ≃ Fin (∑ j : Fin N, D j)`
    for an arbitrary finite family of block dimensions `D : Fin N → ℕ`. -/
def finSigmaEquiv : ∀ {N : ℕ} (D : Fin N → ℕ),
    (Σ j : Fin N, Fin (D j)) ≃ Fin (∑ j : Fin N, D j)
  | 0, D =>
    { toFun := fun x => Fin.elim0 x.1
      invFun := fun y => Fin.elim0 y
      left_inv := fun x => Fin.elim0 x.1
      right_inv := fun y => Fin.elim0 y }
  | N + 1, D =>
    let D_init : Fin N → ℕ := fun j => D (Fin.castSucc j)
    let splitSigma : (Σ j : Fin (N + 1), Fin (D j)) ≃
        (Σ j : Fin N, Fin (D_init j)) ⊕ Fin (D (Fin.last N)) :=
      { toFun := fun ⟨⟨jv, jp⟩, a⟩ =>
          if h : jv < N then
            Sum.inl ⟨⟨jv, h⟩, a⟩
          else
            Sum.inr (Fin.cast (by congr 1; ext; dsimp [Fin.last]; omega) a)
        invFun := fun s =>
          match s with
          | Sum.inl ⟨j, a⟩ => ⟨Fin.castSucc j, a⟩
          | Sum.inr a => ⟨Fin.last N, a⟩
        left_inv := by
          rintro ⟨⟨jv, jp⟩, a⟩
          dsimp
          by_cases h : jv < N
          · simp only [h, ↓reduceDIte]
            rfl
          · simp only [h, ↓reduceDIte]
            have hjv : jv = N := by omega
            subst hjv
            rfl
        right_inv := by
          rintro (⟨⟨jv, jp⟩, a⟩ | a)
          · dsimp [Fin.castSucc]
            simp [jp]
          · dsimp [Fin.last]
            simp }
    splitSigma.trans
      (((finSigmaEquiv D_init).sumCongr (Equiv.refl (Fin (D (Fin.last N))))).trans
        (finSumFinEquiv.trans (finCongr (Fin.sum_univ_castSucc D).symm)))

/-- Isometric block-inclusion matrix `V_j : Matrix (Fin (∑ k, D k)) (Fin (D j)) ℂ`
    embedding the `j`-th direct-sum summand into `⨁_{k : Fin N} ℂ^{D k}`. -/
def blockIso {N : ℕ} (D : Fin N → ℕ) (j : Fin N) :
    Matrix (Fin (∑ k : Fin N, D k)) (Fin (D j)) ℂ :=
  Matrix.of fun p a => if (finSigmaEquiv D).symm p = ⟨j, a⟩ then 1 else 0

lemma blockIso_conjTranspose_mul_self {N : ℕ} (D : Fin N → ℕ) (j : Fin N) :
    (blockIso D j)ᴴ * blockIso D j = 1 := by
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, blockIso, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq, Finset.sum_eq_single ((finSigmaEquiv D) ⟨j, a⟩)]
    · simp
    · intro p _ hp
      have hne : (finSigmaEquiv D).symm p ≠ ⟨j, a⟩ :=
        fun h => hp (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne hab]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hpa : (finSigmaEquiv D).symm p = ⟨j, a⟩
    · rw [hpa]
      have hne_ab : (⟨j, a⟩ : Σ k : Fin N, Fin (D k)) ≠ ⟨j, b⟩ :=
        fun h => hab (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      simp only [↓reduceIte, hne_ab, star_one, one_mul]
    · simp [hpa]

lemma blockIso_conjTranspose_mul_ne {N : ℕ} (D : Fin N → ℕ) {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    (blockIso D j₁)ᴴ * blockIso D j₂ = 0 := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, conjTranspose_apply, blockIso, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp1 : (finSigmaEquiv D).symm p = ⟨j₁, a₁⟩
  · rw [hp1]
    have hne_12 : (⟨j₁, a₁⟩ : Σ k : Fin N, Fin (D k)) ≠ ⟨j₂, a₂⟩ :=
      fun h => hne (Sigma.mk.inj_iff.mp h).1
    simp only [↓reduceIte, hne_12, star_one, one_mul]
  · simp [hp1]

lemma sum_blockIso_mul_conjTranspose {N : ℕ} (D : Fin N → ℕ) :
    (∑ j : Fin N, blockIso D j * (blockIso D j)ᴴ) = 1 := by
  ext p q
  rw [mat_sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, blockIso, Matrix.of_apply]
  let sp := (finSigmaEquiv D).symm p
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.one_apply_eq, Finset.sum_eq_single sp.1]
    · rw [Finset.sum_eq_single sp.2]
      · have heq : (finSigmaEquiv D).symm p = ⟨sp.1, sp.2⟩ := Sigma.eta sp
        simp [heq]
      · intro a _ ha
        have hne : (finSigmaEquiv D).symm p ≠ ⟨sp.1, a⟩ := by
          intro h
          have h2 : sp = ⟨sp.1, a⟩ := h
          exact ha (eq_of_heq (Sigma.mk.inj_iff.mp h2).2).symm
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro j _ hj
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : (finSigmaEquiv D).symm p ≠ ⟨j, a⟩ :=
        fun h => hj (congrArg Sigma.fst h).symm
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne hpq]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases hp : (finSigmaEquiv D).symm p = ⟨j, a⟩
    · have hq : (finSigmaEquiv D).symm q ≠ ⟨j, a⟩ :=
        fun h => hpq ((finSigmaEquiv D).symm.injective (hp.trans h.symm))
      simp [hp, hq]
    · simp [hp]

/-- Direct-sum block-diagonal matrix `⨁_{j : Fin N} M j` on `Fin (∑ j, D j)`. -/
def directSumMat {N : ℕ} (D : Fin N → ℕ)
    (M : ∀ j : Fin N, Matrix (Fin (D j)) (Fin (D j)) ℂ) :
    Matrix (Fin (∑ j : Fin N, D j)) (Fin (∑ j : Fin N, D j)) ℂ :=
  ∑ j : Fin N, blockIso D j * M j * (blockIso D j)ᴴ

lemma isPSD_directSumMat {N : ℕ} {D : Fin N → ℕ}
    {M : ∀ j : Fin N, Matrix (Fin (D j)) (Fin (D j)) ℂ}
    (hM : ∀ j : Fin N, IsPSD (M j)) :
    IsPSD (directSumMat D M) :=
  isPSD_sum Finset.univ (fun j => blockIso D j * M j * (blockIso D j)ᴴ)
    (fun j _ => (hM j).conj (blockIso D j))

lemma trace_directSumMat {N : ℕ} (D : Fin N → ℕ)
    (M : ∀ j : Fin N, Matrix (Fin (D j)) (Fin (D j)) ℂ) :
    Matrix.trace (directSumMat D M) = ∑ j : Fin N, Matrix.trace (M j) := by
  unfold directSumMat
  rw [trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_cycle (blockIso D j) (M j) (blockIso D j)ᴴ,
    blockIso_conjTranspose_mul_self, Matrix.one_mul]

lemma directSumMat_mul {N : ℕ} (D : Fin N → ℕ)
    (M₁ M₂ : ∀ j : Fin N, Matrix (Fin (D j)) (Fin (D j)) ℂ) :
    directSumMat D M₁ * directSumMat D M₂ =
      directSumMat D (fun j => M₁ j * M₂ j) := by
  unfold directSumMat
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Matrix.mul_sum]
  refine (Finset.sum_eq_single j₁ ?_ ?_).trans ?_
  · intro j₂ _ hj₂
    calc
      (blockIso D j₁ * M₁ j₁ * (blockIso D j₁)ᴴ) *
          (blockIso D j₂ * M₂ j₂ * (blockIso D j₂)ᴴ)
          = blockIso D j₁ * M₁ j₁ * ((blockIso D j₁)ᴴ * blockIso D j₂) *
              M₂ j₂ * (blockIso D j₂)ᴴ := by simp [Matrix.mul_assoc]
      _ = 0 := by
            rw [blockIso_conjTranspose_mul_ne D (Ne.symm hj₂)]
            simp
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · calc
      (blockIso D j₁ * M₁ j₁ * (blockIso D j₁)ᴴ) *
          (blockIso D j₁ * M₂ j₁ * (blockIso D j₁)ᴴ)
          = blockIso D j₁ * M₁ j₁ * ((blockIso D j₁)ᴴ * blockIso D j₁) *
              M₂ j₁ * (blockIso D j₁)ᴴ := by simp [Matrix.mul_assoc]
      _ = blockIso D j₁ * (M₁ j₁ * M₂ j₁) * (blockIso D j₁)ᴴ := by
            rw [blockIso_conjTranspose_mul_self, Matrix.mul_one]
            simp [Matrix.mul_assoc]

/-- Lifted block inclusion `I_{dSys} ⊗ V_j` on a composite `System ⊗ Catalyst` space. -/
def sysBlockIso {N : ℕ} (dSys : ℕ) (D : Fin N → ℕ) (j : Fin N) :
    Matrix (Fin (dSys * ∑ k : Fin N, D k)) (Fin (dSys * D j)) ℂ :=
  matTensorRect (1 : Matrix (Fin dSys) (Fin dSys) ℂ) (blockIso D j)

lemma sysBlockIso_conjTranspose_mul_self {N : ℕ} (dSys : ℕ) (D : Fin N → ℕ) (j : Fin N) :
    (sysBlockIso dSys D j)ᴴ * sysBlockIso dSys D j = 1 := by
  unfold sysBlockIso
  rw [matTensorRect_conjTranspose, matTensorRect_mul, conjTranspose_one, Matrix.mul_one,
    blockIso_conjTranspose_mul_self, ← matTensor_eq_rect, matTensor_one]

lemma sysBlockIso_conjTranspose_mul_ne {N : ℕ} (dSys : ℕ) (D : Fin N → ℕ)
    {j₁ j₂ : Fin N} (hne : j₁ ≠ j₂) :
    (sysBlockIso dSys D j₁)ᴴ * sysBlockIso dSys D j₂ = 0 := by
  unfold sysBlockIso
  rw [matTensorRect_conjTranspose, matTensorRect_mul, conjTranspose_one, Matrix.mul_one,
    blockIso_conjTranspose_mul_ne D hne]
  ext p q; simp [matTensorRect]

lemma sum_sysBlockIso_mul_conjTranspose {N : ℕ} (dSys : ℕ) (D : Fin N → ℕ) :
    (∑ j : Fin N, sysBlockIso dSys D j * (sysBlockIso dSys D j)ᴴ) = 1 := by
  have h1 : (∑ j : Fin N, sysBlockIso dSys D j * (sysBlockIso dSys D j)ᴴ) =
      (1 : Matrix (Fin dSys) (Fin dSys) ℂ) ⊗ₘ
        (∑ j : Fin N, blockIso D j * (blockIso D j)ᴴ) := by
    rw [matTensor_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold sysBlockIso
    rw [matTensorRect_conjTranspose, matTensorRect_mul, conjTranspose_one, Matrix.mul_one,
      matTensor_eq_rect]
  rw [h1, sum_blockIso_mul_conjTranspose, matTensor_one]

lemma matTensor_directSumMat {N dSys : ℕ} (D : Fin N → ℕ)
    (ρ : Matrix (Fin dSys) (Fin dSys) ℂ)
    (M : ∀ j : Fin N, Matrix (Fin (D j)) (Fin (D j)) ℂ) :
    ρ ⊗ₘ directSumMat D M =
      ∑ j : Fin N, sysBlockIso dSys D j * (ρ ⊗ₘ M j) * (sysBlockIso dSys D j)ᴴ := by
  unfold directSumMat
  rw [matTensor_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold sysBlockIso
  have hρ : ρ = (1 : Matrix (Fin dSys) (Fin dSys) ℂ) * ρ * (1 : Matrix (Fin dSys) (Fin dSys) ℂ)ᴴ := by
    simp
  conv_lhs => arg 1; rw [hρ]
  simp only [matTensor_eq_rect, matTensorRect_conjTranspose, matTensorRect_mul]

private lemma sum_sigma_univ {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {M : Type*} [AddCommMonoid M] (f : (Σ a, β a) → M) :
    (∑ x : Σ a, β a, f x) = ∑ a : α, ∑ b : β a, f ⟨a, b⟩ := by
  change (Finset.univ.sigma fun _ => Finset.univ).sum f = _
  exact Finset.sum_sigma _ _ _

private lemma sum_finSigmaEquiv_symm {N : ℕ} {R : Fin N → ℕ} {α : Type*} [AddCommMonoid α]
    (G : (Σ j : Fin N, Fin (R j)) → α) :
    (∑ idx : Fin (∑ j : Fin N, R j), G ((finSigmaEquiv R).symm idx)) =
      ∑ j : Fin N, ∑ a : Fin (R j), G ⟨j, a⟩ := by
  rw [(finSigmaEquiv R).symm.sum_comp G]
  exact sum_sigma_univ G

lemma matTensor_smul_right {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (c : ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    A ⊗ₘ (c • B) = c • (A ⊗ₘ B) := by
  ext p q
  simp only [matTensor_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Universal Block-Routed Physical `CPTPMap`:
    given a block classical-index-map map `σ : Fin N → Fin N` and branch channels
    `Ψ j : CPTPMap (d₁ * D j) (d₂ * D (σ j))`, assembles a single finite-Kraus `CPTPMap`
    from `d₁ * ∑ k, D k` to `d₂ * ∑ k, D k` acting via `Ψ j` on the `j`-th block and
    classical-index-map its output into the `σ j`-th block. -/
def blockRoutedCPTP {N d₁ d₂ : ℕ} (D : Fin N → ℕ) (σ : Fin N → Fin N)
    (Ψ : ∀ j : Fin N, CPTPMap (d₁ * D j) (d₂ * D (σ j))) :
    CPTPMap (d₁ * ∑ k : Fin N, D k) (d₂ * ∑ k : Fin N, D k) where
  r := ∑ j : Fin N, (Ψ j).r
  K := fun idx =>
    let p := (finSigmaEquiv (fun j => (Ψ j).r)).symm idx
    sysBlockIso d₂ D (σ p.1) * ((Ψ p.1).K p.2) * (sysBlockIso d₁ D p.1)ᴴ
  trace_preserving := by
    rw [sum_finSigmaEquiv_symm (R := fun j => (Ψ j).r)
      (G := fun p =>
        (sysBlockIso d₂ D (σ p.1) * ((Ψ p.1).K p.2) * (sysBlockIso d₁ D p.1)ᴴ)ᴴ *
        (sysBlockIso d₂ D (σ p.1) * ((Ψ p.1).K p.2) * (sysBlockIso d₁ D p.1)ᴴ))]
    have hinner : ∀ j : Fin N,
        (∑ a : Fin ((Ψ j).r),
          (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ)ᴴ *
          (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ)) =
        sysBlockIso d₁ D j * (sysBlockIso d₁ D j)ᴴ := by
      intro j
      have hterm : ∀ a : Fin ((Ψ j).r),
          (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ)ᴴ *
            (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ) =
          sysBlockIso d₁ D j * (((Ψ j).K a)ᴴ * (Ψ j).K a) * (sysBlockIso d₁ D j)ᴴ := by
        intro a
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        calc
          sysBlockIso d₁ D j * (((Ψ j).K a)ᴴ * (sysBlockIso d₂ D (σ j))ᴴ) *
              (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ)
              = sysBlockIso d₁ D j * ((Ψ j).K a)ᴴ *
                  ((sysBlockIso d₂ D (σ j))ᴴ * sysBlockIso d₂ D (σ j)) *
                  (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ := by simp [Matrix.mul_assoc]
          _ = sysBlockIso d₁ D j * (((Ψ j).K a)ᴴ * (Ψ j).K a) * (sysBlockIso d₁ D j)ᴴ := by
                rw [sysBlockIso_conjTranspose_mul_self, Matrix.mul_one]
                simp [Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, (Ψ j).trace_preserving, Matrix.mul_one]
    simp_rw [hinner]
    exact sum_sysBlockIso_mul_conjTranspose d₁ D

lemma blockRoutedCPTP_apply_directSumMat {N d₁ d₂ : ℕ} (D : Fin N → ℕ)
    (σ : Fin N → Fin N) (Ψ : ∀ j : Fin N, CPTPMap (d₁ * D j) (d₂ * D (σ j)))
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (M : ∀ j : Fin N, Matrix (Fin (D j)) (Fin (D j)) ℂ) :
    (blockRoutedCPTP D σ Ψ).apply (ρ ⊗ₘ directSumMat D M) =
      ∑ j : Fin N, sysBlockIso d₂ D (σ j) *
        ((Ψ j).apply (ρ ⊗ₘ M j)) * (sysBlockIso d₂ D (σ j))ᴴ := by
  unfold CPTPMap.apply blockRoutedCPTP
  dsimp only
  rw [sum_finSigmaEquiv_symm (R := fun j => (Ψ j).r)
    (G := fun p =>
      (sysBlockIso d₂ D (σ p.1) * ((Ψ p.1).K p.2) * (sysBlockIso d₁ D p.1)ᴴ) *
      (ρ ⊗ₘ directSumMat D M) *
      (sysBlockIso d₂ D (σ p.1) * ((Ψ p.1).K p.2) * (sysBlockIso d₁ D p.1)ᴴ)ᴴ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matTensor_directSumMat]
  have hsingle : ∀ a : Fin ((Ψ j).r),
      (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ) *
        (∑ j₀ : Fin N, sysBlockIso d₁ D j₀ * (ρ ⊗ₘ M j₀) * (sysBlockIso d₁ D j₀)ᴴ) *
        (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ)ᴴ =
      sysBlockIso d₂ D (σ j) * ((Ψ j).K a * (ρ ⊗ₘ M j) * ((Ψ j).K a)ᴴ) *
        (sysBlockIso d₂ D (σ j))ᴴ := by
    intro a
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_sum, Matrix.sum_mul]
    refine (Finset.sum_eq_single j ?_ ?_).trans ?_
    · intro j₀ _ hj₀
      calc
        (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ) *
            (sysBlockIso d₁ D j₀ * (ρ ⊗ₘ M j₀) * (sysBlockIso d₁ D j₀)ᴴ) *
            (sysBlockIso d₁ D j * (((Ψ j).K a)ᴴ * (sysBlockIso d₂ D (σ j))ᴴ))
            = sysBlockIso d₂ D (σ j) * (Ψ j).K a *
                ((sysBlockIso d₁ D j)ᴴ * sysBlockIso d₁ D j₀) *
                (ρ ⊗ₘ M j₀) * (sysBlockIso d₁ D j₀)ᴴ *
                (sysBlockIso d₁ D j * (((Ψ j).K a)ᴴ * (sysBlockIso d₂ D (σ j))ᴴ)) := by
              simp [Matrix.mul_assoc]
        _ = 0 := by
              rw [sysBlockIso_conjTranspose_mul_ne d₁ D (Ne.symm hj₀)]
              simp
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · calc
        (sysBlockIso d₂ D (σ j) * (Ψ j).K a * (sysBlockIso d₁ D j)ᴴ) *
            (sysBlockIso d₁ D j * (ρ ⊗ₘ M j) * (sysBlockIso d₁ D j)ᴴ) *
            (sysBlockIso d₁ D j * (((Ψ j).K a)ᴴ * (sysBlockIso d₂ D (σ j))ᴴ))
            = sysBlockIso d₂ D (σ j) * (Ψ j).K a *
                ((sysBlockIso d₁ D j)ᴴ * sysBlockIso d₁ D j) *
                (ρ ⊗ₘ M j) *
                ((sysBlockIso d₁ D j)ᴴ * sysBlockIso d₁ D j) *
                ((Ψ j).K a)ᴴ * (sysBlockIso d₂ D (σ j))ᴴ := by simp [Matrix.mul_assoc]
        _ = sysBlockIso d₂ D (σ j) * ((Ψ j).K a * (ρ ⊗ₘ M j) * ((Ψ j).K a)ᴴ) *
              (sysBlockIso d₂ D (σ j))ᴴ := by
              rw [sysBlockIso_conjTranspose_mul_self, Matrix.mul_one, Matrix.mul_one]
              simp [Matrix.mul_assoc]
  simp_rw [hsingle, ← Matrix.sum_mul, ← Matrix.mul_sum]

/-! ### 3C. Explicit Cyclic-Shift Catalyst and Physical `CPTPMap` for Arbitrary `h, d₁, d₂, N ≥ 1` -/

/-- Exact dimension `d₁^{N - 1 - j} * d₂^j` of the `j`-th slot (`j ∈ Fin N`) of the cyclic catalyst. -/
abbrev cyclicBlockDim (d₁ d₂ N : ℕ) (j : Fin N) : ℕ :=
  d₁ ^ (N - 1 - j.1) * d₂ ^ j.1

/-- Total Hilbert-space dimension `∑_{j = 0}^{N - 1} d₁^{N - 1 - j} d₂^j` of the cyclic catalyst. -/
abbrev cyclicCatalystDim (d₁ d₂ N : ℕ) : ℕ :=
  ∑ j : Fin N, cyclicBlockDim d₁ d₂ N j

/-- State `X_i^{⊗ (N - 1 - j)} ⊗ Y_i^{⊗ j}` stored in the `j`-th classical slot under hypothesis `i`. -/
def cyclicSlotState {h d₁ d₂ : ℕ} (X : Experiment h d₁) (Y : Experiment h d₂)
    (N : ℕ) (i : Fin h) (j : Fin N) :
    Matrix (Fin (cyclicBlockDim d₁ d₂ N j)) (Fin (cyclicBlockDim d₁ d₂ N j)) ℂ :=
  matTensorPow (X i) (N - 1 - j.1) ⊗ₘ matTensorPow (Y i) j.1

/-- Universal orthogonal-label direct-sum cyclic-shift catalyst
    `T = (1 / N) ⨁_{j = 0}^{N - 1} X^{⊗ (N - 1 - j)} ⊗ Y^{⊗ j}`. -/
def cyclicShiftCatalyst {h d₁ d₂ : ℕ}
    (X : Experiment h d₁) (Y : Experiment h d₂) (N : ℕ) :
    Experiment h (cyclicCatalystDim d₁ d₂ N) :=
  fun i =>
    (((1 / (N : ℝ) : ℝ) : ℂ)) •
      directSumMat (cyclicBlockDim d₁ d₂ N) (cyclicSlotState X Y N i)

lemma cyclicCatalystDim_pos {d₁ d₂ N : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hN : 1 ≤ N) :
    0 < cyclicCatalystDim d₁ d₂ N := by
  unfold cyclicCatalystDim
  let j₀ : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩
  have hj₀_pos : 0 < cyclicBlockDim d₁ d₂ N j₀ :=
    Nat.mul_pos (Nat.pow_pos hd₁) (Nat.pow_pos hd₂)
  exact Nat.lt_of_lt_of_le hj₀_pos
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))

/-- `cyclicShiftCatalyst X Y N` is a physically valid experiment (`IsValidExperiment`) for all `N ≥ 1`. -/
theorem isValidExperiment_cyclicShiftCatalyst {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsValidExperiment X) (hY : IsValidExperiment Y)
    {N : ℕ} (hN : 1 ≤ N) :
    IsValidExperiment (cyclicShiftCatalyst X Y N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hN_pos)
  intro i
  unfold cyclicShiftCatalyst
  have hslot_dens : ∀ j : Fin N, IsDensityMatrix (cyclicSlotState X Y N i j) := by
    intro j
    unfold cyclicSlotState
    have h1 := isDensityMatrix_matTensorPow (hX i) (N - 1 - j.1)
    have h2 := isDensityMatrix_matTensorPow (hY i) j.1
    refine ⟨h1.1.matTensor h2.1, ?_⟩
    rw [matTensor_trace, h1.2, h2.2, mul_one]
  refine ⟨(isPSD_directSumMat fun j => (hslot_dens j).1).smul_real
    (div_nonneg zero_le_one (le_of_lt hN_pos)), ?_⟩
  rw [trace_smul, trace_directSumMat]
  have hsum : (∑ j : Fin N, Matrix.trace (cyclicSlotState X Y N i j)) = (N : ℂ) := by
    simp_rw [(hslot_dens _).2]
    simp
  rw [hsum, smul_eq_mul]
  push_cast
  exact one_div_mul_cancel hN_ne

/-- `cyclicShiftCatalyst X Y N` is pairwise non-orthogonal (`IsPairwiseNonOrthogonal`)
    whenever `X` and `Y` are pairwise non-orthogonal and `N ≥ 1`. -/
theorem isPairwiseNonOrthogonal_cyclicShiftCatalyst {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsPairwiseNonOrthogonal X) (hY : IsPairwiseNonOrthogonal Y)
    {N : ℕ} (hN : 1 ≤ N) :
    IsPairwiseNonOrthogonal (cyclicShiftCatalyst X Y N) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  refine ⟨cyclicCatalystDim_pos hX.1 hY.1 hN,
    isValidExperiment_cyclicShiftCatalyst hX.2.1 hY.2.1 hN, fun i₁ i₂ => ?_⟩
  unfold cyclicShiftCatalyst
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, directSumMat_mul,
    trace_smul, trace_directSumMat, smul_eq_mul]
  rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]
  have hc_pos : 0 < (1 / (N : ℝ)) * (1 / (N : ℝ)) :=
    mul_pos (div_pos zero_lt_one hN_pos) (div_pos zero_lt_one hN_pos)
  refine mul_pos hc_pos ?_
  have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun j _ => ?_) hne_univ
  unfold cyclicSlotState
  rw [matTensor_mul, matTensor_trace,
    trace_mul_psd_eq_ofReal_re
      (isPSD_matTensorPow (hX.2.1 i₁).1 _) (isPSD_matTensorPow (hX.2.1 i₂).1 _),
    trace_mul_psd_eq_ofReal_re
      (isPSD_matTensorPow (hY.2.1 i₁).1 _) (isPSD_matTensorPow (hY.2.1 i₂).1 _),
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos
    (trace_mul_matTensorPow_pos (hX.2.1 i₁).1 (hX.2.1 i₂).1 (hX.2.2 i₁ i₂) _)
    (trace_mul_matTensorPow_pos (hY.2.1 i₁).1 (hY.2.1 i₂).1 (hY.2.2 i₁ i₂) _)

/-- Cyclic decrement permutation `σ : Fin N ≃ Fin N` sending `0 ↦ N - 1` and `j ↦ j - 1` (`j > 0`). -/
def cyclicPrevEquiv {N : ℕ} (hN : 1 ≤ N) : Fin N ≃ Fin N where
  toFun j := if j.1 = 0 then ⟨N - 1, by omega⟩ else ⟨j.1 - 1, by omega⟩
  invFun k := if h : k.1 + 1 < N then ⟨k.1 + 1, h⟩ else ⟨0, by omega⟩
  left_inv j := by
    dsimp
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]
      have hnot : ¬ (N - 1 + 1 < N) := by omega
      simp only [hnot, ↓reduceDIte]
      ext; exact hj0.symm
    · simp only [hj0, ↓reduceIte]
      have hlt : j.1 - 1 + 1 < N := by omega
      simp only [hlt, ↓reduceDIte]
      ext; dsimp; omega
  right_inv k := by
    dsimp
    by_cases hk : k.1 + 1 < N
    · simp only [hk, ↓reduceDIte]
      have hne : k.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      ext; dsimp
    · simp only [hk, ↓reduceDIte]
      ext; dsimp; omega

private lemma castDimCPTP_matTensor_slot {dSys d₁ d₂ a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    (ρ : Matrix (Fin dSys) (Fin dSys) ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (castDimCPTP (by subst ha; subst hb; rfl :
        dSys * (d₁ ^ a₁ * d₂ ^ b₁) = dSys * (d₁ ^ a₂ * d₂ ^ b₂))).apply
      (ρ ⊗ₘ (matTensorPow A a₁ ⊗ₘ matTensorPow B b₁)) =
      ρ ⊗ₘ (matTensorPow A a₂ ⊗ₘ matTensorPow B b₂) := by
  subst ha; subst hb
  ext p q
  unfold castDimCPTP
  rw [permCPTP_apply_entry]
  rfl

private lemma castDimCPTP_matTensorPow {d a₁ a₂ : ℕ}
    (ha : a₁ = a₂) (A : Matrix (Fin d) (Fin d) ℂ) :
    (castDimCPTP (by subst ha; rfl : d ^ a₁ = d ^ a₂)).apply (matTensorPow A a₁) =
      matTensorPow A a₂ := by
  subst ha
  ext p q
  unfold castDimCPTP
  rw [permCPTP_apply_entry]
  rfl

/-- Branch physical `CPTPMap` on slot `j ∈ Fin N`:
    - For `j = 0`: collects the fresh input `X` together with `X^{⊗ (N - 1)}`, applies the
      `N`-block channel `Φ_N : X^{⊗ N} ↦ Y^{⊗ N}`, emits one copy of `Y`, and stores the
      remaining `Y^{⊗ (N - 1)}` into slot `N - 1`.
    - For `j > 0`: directly emits one copy of `Y` from `Y^{⊗ j}`, absorbs the fresh input `X`
      into `X^{⊗ (N - 1 - j)}` to form `X^{⊗ (N - 1 - (j - 1))}`, and decrements the slot to `j - 1`. -/
def cyclicBranchCPTP {d₁ d₂ N : ℕ} (hN : 1 ≤ N)
    (Φ_N : CPTPMap (d₁ ^ N) (d₂ ^ N)) (j : Fin N) :
    CPTPMap (d₁ * cyclicBlockDim d₁ d₂ N j)
      (d₂ * cyclicBlockDim d₁ d₂ N (cyclicPrevEquiv hN j)) :=
  if hj0 : j.1 = 0 then
    let ha_in : N - 1 - j.1 = N - 1 := by omega
    let hb_in : j.1 = 0 := hj0
    let c_in1 : CPTPMap (d₁ * cyclicBlockDim d₁ d₂ N j) (d₁ * (d₁ ^ (N - 1) * 1)) :=
      castDimCPTP (by change d₁ * (d₁ ^ (N - 1 - j.1) * d₂ ^ j.1) = _; rw [ha_in, hb_in, Nat.pow_zero])
    let c_in2 : CPTPMap (d₁ * (d₁ ^ (N - 1) * 1)) (d₁ * d₁ ^ (N - 1)) :=
      (CPTPMap.id d₁).tensor (permCPTP (matTensorOneRightEquiv (d₁ ^ (N - 1))))
    let c_in3 : CPTPMap (d₁ * d₁ ^ (N - 1)) (d₁ ^ (N - 1) * d₁) :=
      permCPTP (matTensorCommEquiv d₁ (d₁ ^ (N - 1)))
    let c_in4 : CPTPMap (d₁ ^ (N - 1) * d₁) (d₁ ^ N) :=
      castDimCPTP (by rw [← Nat.pow_succ]; congr 1; omega)
    let c_out1 : CPTPMap (d₂ ^ N) (d₂ ^ (N - 1) * d₂) :=
      castDimCPTP (by rw [← Nat.pow_succ]; congr 1; omega)
    let c_out2 : CPTPMap (d₂ ^ (N - 1) * d₂) (d₂ * d₂ ^ (N - 1)) :=
      permCPTP (matTensorCommEquiv (d₂ ^ (N - 1)) d₂)
    let c_out3 : CPTPMap (d₂ * d₂ ^ (N - 1)) (d₂ * (1 * d₂ ^ (N - 1))) :=
      (CPTPMap.id d₂).tensor (permCPTP (matTensorOneLeftEquiv (d₂ ^ (N - 1))).symm)
    let ha_out : 0 = N - 1 - (cyclicPrevEquiv hN j).1 := by
      dsimp [cyclicPrevEquiv]; simp only [hj0, ↓reduceIte]; omega
    let hb_out : N - 1 = (cyclicPrevEquiv hN j).1 := by
      dsimp [cyclicPrevEquiv]; simp only [hj0, ↓reduceIte]
    let c_out4 : CPTPMap (d₂ * (1 * d₂ ^ (N - 1)))
        (d₂ * cyclicBlockDim d₁ d₂ N (cyclicPrevEquiv hN j)) :=
      castDimCPTP (by
        change d₂ * (1 * d₂ ^ (N - 1)) =
          d₂ * (d₁ ^ (N - 1 - (cyclicPrevEquiv hN j).1) * d₂ ^ (cyclicPrevEquiv hN j).1)
        rw [← ha_out, ← hb_out, Nat.pow_zero])
    c_out4.comp (c_out3.comp (c_out2.comp (c_out1.comp
      (Φ_N.comp (c_in4.comp (c_in3.comp (c_in2.comp c_in1)))))))
  else
    let k : ℕ := j.1 - 1
    let hb_in : j.1 = k + 1 := by dsimp [k]; omega
    let c_in : CPTPMap (d₁ * cyclicBlockDim d₁ d₂ N j)
        (d₁ * (d₁ ^ (N - 1 - j.1) * (d₂ ^ k * d₂))) :=
      castDimCPTP (by
        change d₁ * (d₁ ^ (N - 1 - j.1) * d₂ ^ j.1) = _
        rw [hb_in, Nat.pow_succ])
    let c_shift : CPTPMap (d₁ * (d₁ ^ (N - 1 - j.1) * (d₂ ^ k * d₂)))
        (d₂ * ((d₁ ^ (N - 1 - j.1) * d₁) * d₂ ^ k)) :=
      permCPTP (fourFactorShiftEquiv d₁ (d₁ ^ (N - 1 - j.1)) (d₂ ^ k) d₂)
    let ha_out : (N - 1 - j.1) + 1 = N - 1 - (cyclicPrevEquiv hN j).1 := by
      dsimp [cyclicPrevEquiv]; simp only [hj0, ↓reduceIte]; have _ := j.2; omega
    let hb_out : k = (cyclicPrevEquiv hN j).1 := by
      dsimp [cyclicPrevEquiv, k]; simp only [hj0, ↓reduceIte]
    let c_out : CPTPMap (d₂ * ((d₁ ^ (N - 1 - j.1) * d₁) * d₂ ^ k))
        (d₂ * cyclicBlockDim d₁ d₂ N (cyclicPrevEquiv hN j)) :=
      castDimCPTP (by
        change _ = d₂ * (d₁ ^ (N - 1 - (cyclicPrevEquiv hN j).1) * d₂ ^ (cyclicPrevEquiv hN j).1)
        rw [← ha_out, ← hb_out, Nat.pow_succ])
    c_out.comp (c_shift.comp c_in)

lemma cyclicBranchCPTP_apply_slot {h d₁ d₂ N : ℕ} (hN : 1 ≤ N)
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (Φ_N : CPTPMap (d₁ ^ N) (d₂ ^ N))
    (hΦ_N : ∀ i : Fin h, Φ_N.apply (matTensorPow (X i) N) = matTensorPow (Y i) N)
    (i : Fin h) (j : Fin N) :
    (cyclicBranchCPTP hN Φ_N j).apply (X i ⊗ₘ cyclicSlotState X Y N i j) =
      Y i ⊗ₘ cyclicSlotState X Y N i (cyclicPrevEquiv hN j) := by
  unfold cyclicBranchCPTP
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceDIte]
    simp only [CPTPMap.comp_apply]
    have ha_in : N - 1 - j.1 = N - 1 := by omega
    have h1 : (castDimCPTP (by
        change d₁ * (d₁ ^ (N - 1 - j.1) * d₂ ^ j.1) = d₁ * (d₁ ^ (N - 1) * 1)
        rw [ha_in, hj0, Nat.pow_zero])).apply
        (X i ⊗ₘ cyclicSlotState X Y N i j) =
        X i ⊗ₘ (matTensorPow (X i) (N - 1) ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
      castDimCPTP_matTensor_slot ha_in hj0 (X i) (X i) (Y i)
    rw [h1]
    have h2 : (((CPTPMap.id d₁).tensor
        (permCPTP (matTensorOneRightEquiv (d₁ ^ (N - 1))))).apply
          (X i ⊗ₘ (matTensorPow (X i) (N - 1) ⊗ₘ (1 : Matrix (Fin 1) (Fin 1) ℂ)))) =
        X i ⊗ₘ matTensorPow (X i) (N - 1) := by
      rw [CPTPMap.tensor_apply, CPTPMap.id_apply, permCPTP_matTensorOneRightEquiv_apply]
    rw [h2, permCPTP_matTensorCommEquiv_apply]
    have h3 : (castDimCPTP (by rw [← Nat.pow_succ]; congr 1; omega :
        d₁ ^ (N - 1) * d₁ = d₁ ^ N)).apply
        (matTensorPow (X i) (N - 1) ⊗ₘ X i) = matTensorPow (X i) N :=
      castDimCPTP_matTensorPow (by omega : (N - 1) + 1 = N) (X i)
    rw [h3, hΦ_N i]
    have h4 : (castDimCPTP (by rw [← Nat.pow_succ]; congr 1; omega :
        d₂ ^ N = d₂ ^ (N - 1) * d₂)).apply
        (matTensorPow (Y i) N) = matTensorPow (Y i) (N - 1) ⊗ₘ Y i :=
      castDimCPTP_matTensorPow (by omega : N = (N - 1) + 1) (Y i)
    rw [h4, permCPTP_matTensorCommEquiv_apply]
    have h5 : (((CPTPMap.id d₂).tensor
        (permCPTP (matTensorOneLeftEquiv (d₂ ^ (N - 1))).symm)).apply
          (Y i ⊗ₘ matTensorPow (Y i) (N - 1))) =
        Y i ⊗ₘ ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₘ matTensorPow (Y i) (N - 1)) := by
      rw [CPTPMap.tensor_apply, CPTPMap.id_apply, permCPTP_matTensorOneLeftEquiv_symm_apply]
    rw [h5]
    have ha_out : 0 = N - 1 - (cyclicPrevEquiv hN j).1 := by
      dsimp [cyclicPrevEquiv]; simp only [hj0, ↓reduceIte]; omega
    have hb_out : N - 1 = (cyclicPrevEquiv hN j).1 := by
      dsimp [cyclicPrevEquiv]; simp only [hj0, ↓reduceIte]
    exact castDimCPTP_matTensor_slot ha_out hb_out (Y i) (X i) (Y i)
  · simp only [hj0, ↓reduceDIte]
    simp only [CPTPMap.comp_apply]
    let k : ℕ := j.1 - 1
    have hb_in : j.1 = k + 1 := by dsimp [k]; omega
    have h1 : (castDimCPTP (by
        change d₁ * (d₁ ^ (N - 1 - j.1) * d₂ ^ j.1) =
          d₁ * (d₁ ^ (N - 1 - j.1) * (d₂ ^ k * d₂))
        rw [hb_in, Nat.pow_succ])).apply
        (X i ⊗ₘ cyclicSlotState X Y N i j) =
        X i ⊗ₘ (matTensorPow (X i) (N - 1 - j.1) ⊗ₘ (matTensorPow (Y i) k ⊗ₘ Y i)) :=
      castDimCPTP_matTensor_slot rfl hb_in (X i) (X i) (Y i)
    rw [h1, permCPTP_fourFactorShiftEquiv_apply]
    have ha_out : (N - 1 - j.1) + 1 = N - 1 - (cyclicPrevEquiv hN j).1 := by
      dsimp [cyclicPrevEquiv]; simp only [hj0, ↓reduceIte]; have _ := j.2; omega
    have hb_out : k = (cyclicPrevEquiv hN j).1 := by
      dsimp [cyclicPrevEquiv, k]; simp only [hj0, ↓reduceIte]
    exact castDimCPTP_matTensor_slot ha_out hb_out (Y i) (X i) (Y i)

/-- Explicit finite-Kraus physical cyclic-shift `CPTPMap` implementing `(X ⊗ T) ↦ (Y ⊗ T)`
    from any `N`-block channel `Φ_N : CPTPMap (d₁ ^ N) (d₂ ^ N)`. -/
def cyclicShiftCPTP {d₁ d₂ N : ℕ} (hN : 1 ≤ N)
    (Φ_N : CPTPMap (d₁ ^ N) (d₂ ^ N)) :
    CPTPMap (d₁ * cyclicCatalystDim d₁ d₂ N) (d₂ * cyclicCatalystDim d₁ d₂ N) :=
  blockRoutedCPTP (cyclicBlockDim d₁ d₂ N) (cyclicPrevEquiv hN) (cyclicBranchCPTP hN Φ_N)

/-- Exact action of `cyclicShiftCPTP`: for every hypothesis `i ∈ Fin h`,
    `(cyclicShiftCPTP hN Φ_N).apply ((X ⊗ₑ cyclicShiftCatalyst X Y N) i) = (Y ⊗ₑ cyclicShiftCatalyst X Y N) i`. -/
theorem cyclicShiftCPTP_apply {h d₁ d₂ N : ℕ} (hN : 1 ≤ N)
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (Φ_N : CPTPMap (d₁ ^ N) (d₂ ^ N))
    (hΦ_N : ∀ i : Fin h, Φ_N.apply (matTensorPow (X i) N) = matTensorPow (Y i) N)
    (i : Fin h) :
    (cyclicShiftCPTP hN Φ_N).apply ((X ⊗ₑ cyclicShiftCatalyst X Y N) i) =
      (Y ⊗ₑ cyclicShiftCatalyst X Y N) i := by
  change (cyclicShiftCPTP hN Φ_N).apply
      (X i ⊗ₘ ((((1 / (N : ℝ) : ℝ) : ℂ)) •
        directSumMat (cyclicBlockDim d₁ d₂ N) (cyclicSlotState X Y N i))) =
    Y i ⊗ₘ ((((1 / (N : ℝ) : ℝ) : ℂ)) •
      directSumMat (cyclicBlockDim d₁ d₂ N) (cyclicSlotState X Y N i))
  rw [matTensor_smul_right, matTensor_smul_right, CPTPMap.apply_smul]
  congr 1
  unfold cyclicShiftCPTP
  rw [blockRoutedCPTP_apply_directSumMat]
  simp_rw [cyclicBranchCPTP_apply_slot hN Φ_N hΦ_N i]
  exact ((cyclicPrevEquiv hN).sum_comp
    (fun k => sysBlockIso d₂ (cyclicBlockDim d₁ d₂ N) k *
      (Y i ⊗ₘ cyclicSlotState X Y N i k) *
      (sysBlockIso d₂ (cyclicBlockDim d₁ d₂ N) k)ᴴ)).trans
    (matTensor_directSumMat (cyclicBlockDim d₁ d₂ N) (Y i) (cyclicSlotState X Y N i)).symm

/-- **Universal `N`-Block-to-Single-Copy Cyclic-Shift Physical Catalyst Construction Theorem**:
    For ANY number of hypotheses `h`, ANY dimensions `d₁, d₂`, ANY valid pairwise non-orthogonal
    experiments `X : Experiment h d₁` and `Y : Experiment h d₂`, and ANY block length `N ≥ 1`,
    if `ExactConvertible (expTensorPow X N) (expTensorPow Y N)` holds, then the explicit
    orthogonal-label direct-sum catalyst
    `T = cyclicShiftCatalyst X Y N` (`d_c = ∑_{j = 0}^{N - 1} d₁^{N - 1 - j} d₂^j`)
    satisfies:
    1. `IsValidExperiment T`,
    2. `IsPairwiseNonOrthogonal T`,
    3. `CatalyticConvertibleWith X Y T` (realized by the explicit finite-Kraus `cyclicShiftCPTP`),
    4. `CatalyticConvertible X Y`. -/
theorem exactBlockConvertible_imp_cyclicShift_catalytic {h d₁ d₂ : ℕ}
    {X : Experiment h d₁} {Y : Experiment h d₂}
    (hX : IsPairwiseNonOrthogonal X) (hY : IsPairwiseNonOrthogonal Y)
    {N : ℕ} (hN : 1 ≤ N)
    (hblock : ExactConvertible (expTensorPow X N) (expTensorPow Y N)) :
    IsValidExperiment (cyclicShiftCatalyst X Y N) ∧
    IsPairwiseNonOrthogonal (cyclicShiftCatalyst X Y N) ∧
    CatalyticConvertibleWith X Y (cyclicShiftCatalyst X Y N) ∧
    CatalyticConvertible X Y := by
  have hvalid := isValidExperiment_cyclicShiftCatalyst hX.2.1 hY.2.1 hN
  have hno := isPairwiseNonOrthogonal_cyclicShiftCatalyst hX hY hN
  rcases hblock with ⟨Φ_N, hΦ_N⟩
  have hcat_with : CatalyticConvertibleWith X Y (cyclicShiftCatalyst X Y N) :=
    ⟨cyclicShiftCPTP hN Φ_N, fun i => cyclicShiftCPTP_apply hN Φ_N hΦ_N i⟩
  exact ⟨hvalid, hno, hcat_with, ⟨cyclicCatalystDim d₁ d₂ N, cyclicShiftCatalyst X Y N, hno, hcat_with⟩⟩

/-- Corollary: if `r = 1` is an achievable asymptotic exact rate (or if `X^{⊗ N} → Y^{⊗ N}`
    holds for at least one `N ≥ 1`), then single-shot exact catalytic conversion
    `CatalyticConvertible X Y` holds. -/
theorem achievableExactRate_one_imp_catalyticConvertible {d₁ d₂ : ℕ}
    {X : Experiment 2 d₁} {Y : Experiment 2 d₂}
    (hX : IsPairwiseNonOrthogonal X) (hY : IsPairwiseNonOrthogonal Y)
    (hr1 : AchievableExactRate X Y 1) :
    CatalyticConvertible X Y := by
  rcases hr1 with ⟨_, N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN_ge_N₀ : N₀ ≤ N := le_max_left _ _
  have hN_ge1 : 1 ≤ N := le_max_right _ _
  have hexact := hN₀ N hN_ge_N₀
  have hfl : Nat.floor ((1 : ℝ) * (N : ℝ)) = N := by
    rw [one_mul]; exact Nat.floor_natCast N
  rw [hfl] at hexact
  exact (exactBlockConvertible_imp_cyclicShift_catalytic hX hY hN_ge1 hexact).2.2.2

end ZeroInterDuality
