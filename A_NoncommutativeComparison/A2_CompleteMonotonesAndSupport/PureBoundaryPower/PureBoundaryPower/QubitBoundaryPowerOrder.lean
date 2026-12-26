import PureBoundaryPower.PureBoundaryMeasureRigidity

/-!
# Qubit Boundary Determination of Full-Dimensional Power Monotonicity

This file establishes Pillar II of the library:
1. Full-dimensional Loewner-Heinz operator monotonicity on `Matrix (Fin d) (Fin d) ℂ`
   (`0 ≤ α ≤ 1, 0 ≺ A ≤ B ⟹ A^α ≤ B^α`, `B^(-α) ≤ A^(-α)`, and `log A ≤ log B`), together with
   the sufficiency theorem (`x a ≤ 1, y b ≤ 1`) for pure-state boundary kernel monotonicity
   `|t| ≤ a ⟹ K_t(v, C^x) ≤ K_t(v, C'^x)` and two-slot full-cone monotonicity of all two-parameter
   sandwiched-trace functionals `Tr((D^(q y / (2 z)) C^(s x / z) D^(q y / (2 z)))^z)` (`a = s / z`,
   `b = q / z`) across arbitrary finite dimensions and noncommuting positive-definite pairs.
2. Out-of-range necessity via the second-derivative qubit gradient matrix `B_p`: for any compactly
   supported Borel probability measure `μ_P` whose support exceeds `[-1/x, 1/x]` (so its pushforward
   `ν = (t ↦ x t)_* μ_P` assigns strictly positive mass to `(1, ∞)` or `(-∞, -1)`), there exists a
   dyadic scale `L = 2^n` (`n ∈ ℤ \ {0}`) such that `b(L)^2 > m(L)` and hence `det B_p < 0` at
   rational parameters `p = 1 / (1 + k^2)` for all sufficiently large integers `k`; plus the exact
   mixed negative measure verification `det B_p = -91809 / 13456 < 0` at
   `μ_P = (δ_{-1} + δ_{-1/2}) / 2`, `x = 2`, `L = 1 / 4`, `p = 1 / 101`.
3. Two explicit limit-free rational `2 × 2` positive-definite rank-one counterexamples on true
   `Matrix (Fin 2) (Fin 2) ℂ` (`s = q = 1 / 2, x = 2, y = 1`):
   - Positive-end root fidelity (`μ_P = δ_1`):
     `F(C'^2, D)^2 - F(C^2, D)^2 = -136392 / 349525 < 0 ⟹ F(C'^2, D) < F(C^2, D)`;
   - Negative-end operator geometric mean trace (`μ_P = δ_{-1}`):
     `(Tr(C'^2 #_{1/2} D))^2 - (Tr(C^2 #_{1/2} D))^2 = -12705629790533766264 / 553686436222464843925 < 0`
     `⟹ Tr(C'^2 #_{1/2} D) < Tr(C^2 #_{1/2} D)`.
-/

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal Topology ENNReal
open Matrix MeasureTheory Filter Set

namespace PureBoundaryPower

/-! ## Part 1: Full-Dimensional Loewner-Heinz Theorem and Power Monotonicity Sufficiency -/

/-- Hermitian congruence `A ↦ M * A * M` preserves the Loewner partial order on
`Matrix (Fin d) (Fin d) ℂ`. -/
lemma hermitian_conj_mono {d : ℕ} {M A B : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (hAB : A ≤ B) :
    M * A * M ≤ M * B * M := by
  rw [Matrix.le_iff] at hAB ⊢
  have h_eq : M * B * M - M * A * M = M * (B - A) * Mᴴ := by
    rw [hM.eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [h_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · simp [Matrix.IsHermitian, conjTranspose_mul, hAB.isHermitian.eq, Matrix.mul_assoc]
  · have h_dot : star x ⬝ᵥ ((M * (B - A) * Mᴴ) *ᵥ x) =
        star (Mᴴ *ᵥ x) ⬝ᵥ ((B - A) *ᵥ (Mᴴ *ᵥ x)) := by
      calc
        star x ⬝ᵥ ((M * (B - A) * Mᴴ) *ᵥ x)
            = star x ⬝ᵥ (M *ᵥ (((B - A) * Mᴴ) *ᵥ x)) := by
                rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (star x ᵥ* M) ⬝ᵥ ((B - A) *ᵥ (Mᴴ *ᵥ x)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star (Mᴴ *ᵥ x) ⬝ᵥ ((B - A) *ᵥ (Mᴴ *ᵥ x)) := by
              rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
    rw [h_dot]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAB).2 (Mᴴ *ᵥ x)

/-- **Loewner-Heinz Fractional Power Monotonicity**:
For any dimension `d`, `0 ≤ α ≤ 1`, and positive semidefinite matrices `0 ≤ A ≤ B` in
`Matrix (Fin d) (Fin d) ℂ`, `A^α ≤ B^α`. -/
theorem loewner_heinz_rpow {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA : A.PosSemidef) (hAB : A ≤ B) :
    matRpow A α ≤ matRpow B α := by
  have _hA0 : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ A := hA.nonneg
  exact CFC.rpow_le_rpow ⟨hα0, hα1⟩ hAB

/-- **Loewner-Heinz Operator Logarithm Monotonicity**:
For any dimension `d` and strictly positive matrices `0 ≺ A ≤ B` in `Matrix (Fin d) (Fin d) ℂ`,
`log A ≤ log B`. -/
theorem loewner_heinz_log {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (_hB : B.PosDef) (hAB : A ≤ B) :
    matLog A ≤ matLog B := by
  have hA_sp : IsStrictlyPositive A := posDef_iff_strictlyPositive.mp hA
  exact CFC.log_le_log hAB hA_sp

private lemma inv_le_one_of_one_le_posDef {d : ℕ} {W : Matrix (Fin d) (Fin d) ℂ}
    (hW : W.PosDef) (h1W : (1 : Matrix (Fin d) (Fin d) ℂ) ≤ W) :
    W⁻¹ ≤ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h_sub_eq : W - 1 = hW.isHermitian.cfc (fun x => x - 1) := by
    have h1 : W - 1 = hW.isHermitian.cfc (fun x => x) +
        ((-1 : ℝ) : ℂ) • hW.isHermitian.cfc (fun _ => 1) := by
      rw [hermitian_cfc_id, hermitian_cfc_one]
      simp [sub_eq_add_neg]
    rw [h1, hermitian_cfc_smul, hermitian_cfc_add]
    refine hermitian_cfc_congr hW.isHermitian fun i => by ring
  have h_psd : (hW.isHermitian.cfc (fun x => x - 1)).PosSemidef :=
    h_sub_eq ▸ Matrix.le_iff.mp h1W
  have h_eigs : ∀ i : Fin d, 1 ≤ hW.isHermitian.eigenvalues i := by
    rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply] at h_psd
    have hU : IsUnit (hW.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) :=
      Unitary.isUnit_coe
    rw [hU.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff] at h_psd
    intro i
    have hi := (RCLike.nonneg_iff.mp (h_psd i)).1
    simp only [Function.comp_apply, RCLike.ofReal_re] at hi
    linarith
  rw [Matrix.le_iff]
  have h_inv_eq : (1 : Matrix (Fin d) (Fin d) ℂ) - W⁻¹ =
      hW.isHermitian.cfc (fun x => 1 - x ^ (-1 : ℝ)) := by
    rw [← matRpow_neg_one hW, matRpow_eq_hermitian_cfc hW.posSemidef]
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) - hW.isHermitian.cfc (fun x => x ^ (-1 : ℝ)) =
        hW.isHermitian.cfc (fun _ => 1) +
          ((-1 : ℝ) : ℂ) • hW.isHermitian.cfc (fun x => x ^ (-1 : ℝ)) := by
      rw [hermitian_cfc_one]
      simp [sub_eq_add_neg]
    rw [h1, hermitian_cfc_smul, hermitian_cfc_add]
    refine hermitian_cfc_congr hW.isHermitian fun i => by ring
  rw [h_inv_eq]
  refine hermitian_cfc_posSemidef hW.isHermitian fun i => ?_
  have hi1 : 1 ≤ hW.isHermitian.eigenvalues i := h_eigs i
  rw [Real.rpow_neg_one]
  linarith [inv_le_one_of_one_le₀ hi1]

/-- **Matrix Inversion Antitonicity**:
For strictly positive matrices `0 ≺ A ≤ B` in `Matrix (Fin d) (Fin d) ℂ`, `B⁻¹ ≤ A⁻¹`. -/
theorem loewner_heinz_inv {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  let Ah := matRpow A (1 / 2)
  let Anh := matRpow A (-(1 / 2))
  have hAnh : Anh.PosDef := matRpow_posDef hA (-(1 / 2))
  have hAnh_A_Anh : Anh * A * Anh = 1 := by
    calc
      Anh * A * Anh = matRpow A (-(1 / 2)) * matRpow A 1 * matRpow A (-(1 / 2)) := by
        rw [matRpow_one hA.posSemidef]
      _ = 1 := by
        rw [← matRpow_add hA, ← matRpow_add hA,
          (by ring : -(1 / 2 : ℝ) + 1 + -(1 / 2) = 0), matRpow_zero hA.posSemidef]
  let W := Anh * B * Anh
  have hW : W.PosDef := posDef_sandwich hAnh.isHermitian hAnh.isUnit hB
  have h1W : (1 : Matrix (Fin d) (Fin d) ℂ) ≤ W := by
    rw [← hAnh_A_Anh]
    exact hermitian_conj_mono hAnh.isHermitian hAB
  have hWinv_le : W⁻¹ ≤ 1 := inv_le_one_of_one_le_posDef hW h1W
  have hWinv_eq : W⁻¹ = Ah * B⁻¹ * Ah := by
    have hmul : W * (Ah * B⁻¹ * Ah) = 1 := by
      calc
        (Anh * B * Anh) * (Ah * B⁻¹ * Ah)
            = Anh * (B * (Anh * Ah) * B⁻¹) * Ah := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [matRpow_neg_mul_self hA (1 / 2), Matrix.mul_one,
              Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit),
              Matrix.mul_one, matRpow_neg_mul_self hA (1 / 2)]
    exact Matrix.inv_eq_right_inv hmul
  have h_conj := hermitian_conj_mono hAnh.isHermitian hWinv_le
  have h_lhs : Anh * W⁻¹ * Anh = B⁻¹ := by
    rw [hWinv_eq]
    calc
      Anh * (Ah * B⁻¹ * Ah) * Anh
          = (Anh * Ah) * B⁻¹ * (Ah * Anh) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ := by
          rw [matRpow_neg_mul_self hA (1 / 2), matRpow_mul_neg_self hA (1 / 2),
            Matrix.one_mul, Matrix.mul_one]
  have h_rhs : Anh * 1 * Anh = A⁻¹ := by
    rw [Matrix.mul_one]
    simp only [Anh, ← matRpow_add hA, (by ring : -(1 / 2 : ℝ) + -(1 / 2) = -1),
      matRpow_neg_one hA]
  rwa [h_lhs, h_rhs] at h_conj

/-- **Loewner-Heinz Negative Fractional Power Antitonicity**:
For any dimension `d`, `0 ≤ α ≤ 1`, and strictly positive matrices `0 ≺ A ≤ B` in
`Matrix (Fin d) (Fin d) ℂ`, `B^(-α) ≤ A^(-α)`. -/
theorem loewner_heinz_neg_rpow {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) :
    matRpow B (-α) ≤ matRpow A (-α) := by
  rw [matRpow_neg_eq_inv hB α, matRpow_neg_eq_inv hA α]
  exact loewner_heinz_inv (matRpow_posDef hA α) (matRpow_posDef hB α)
    (loewner_heinz_rpow hα0 hα1 hA.posSemidef hAB)

/-- **Pure-State Boundary Kernel Power Monotonicity Sufficiency (`x a ≤ 1`)**:
Whenever `x > 0`, `a ≥ 0`, and `x a ≤ 1`, for every dimension `d`, unit vector `v`,
strictly positive matrices `0 ≺ C ≤ C'`, and `t ∈ ℝ` with `|t| ≤ a`,
`K_t(v, C^x) ≤ K_t(v, C'^x)`. -/
theorem boundaryKernel_power_mono {d : ℕ} {v : Fin d → ℂ} (hv : IsUnitVec v)
    {C C' : Matrix (Fin d) (Fin d) ℂ} (hC : C.PosDef) (hC' : C'.PosDef) (hCC' : C ≤ C')
    {x a t : ℝ} (hx : 0 < x) (_ha : 0 ≤ a) (hxa : x * a ≤ 1) (ht : |t| ≤ a) :
    boundaryKernel t v (matRpow C x) ≤ boundaryKernel t v (matRpow C' x) := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [boundaryKernel_of_ne_zero ht_neg.ne, boundaryKernel_of_ne_zero ht_neg.ne,
      matRpow_rpow hC x t, matRpow_rpow hC' x t]
    let α := x * (-t)
    have hα0 : 0 ≤ α := mul_nonneg hx.le (neg_pos.mpr ht_neg).le
    have hα1 : α ≤ 1 := by
      have h_nt : -t ≤ a := by
        rw [← abs_of_neg ht_neg]
        exact ht
      exact le_trans (mul_le_mul_of_nonneg_left h_nt hx.le) hxa
    have hexp : x * t = -α := by dsimp [α]; ring
    rw [hexp]
    have h_mat_le : matRpow C' (-α) ≤ matRpow C (-α) :=
      loewner_heinz_neg_rpow hα0 hα1 hC hC' hCC'
    have h_qf_le : quadForm v (matRpow C' (-α)) ≤ quadForm v (matRpow C (-α)) :=
      quadForm_mono v h_mat_le
    have h_log_le : Real.log (quadForm v (matRpow C' (-α))) ≤
        Real.log (quadForm v (matRpow C (-α))) :=
      Real.log_le_log (quadForm_pos_of_posDef hv (matRpow_posDef hC' (-α))) h_qf_le
    exact div_le_div_of_nonpos_of_le ht_neg.le h_log_le
  · rw [boundaryKernel_zero, boundaryKernel_zero, matLog_matRpow hC x, matLog_matRpow hC' x,
      quadForm_smul_real, quadForm_smul_real]
    exact mul_le_mul_of_nonneg_left (quadForm_mono v (loewner_heinz_log hC hC' hCC')) hx.le
  · rw [boundaryKernel_of_ne_zero ht_pos.ne', boundaryKernel_of_ne_zero ht_pos.ne',
      matRpow_rpow hC x t, matRpow_rpow hC' x t]
    have hxt0 : 0 ≤ x * t := mul_nonneg hx.le ht_pos.le
    have hxt1 : x * t ≤ 1 := by
      have ht_le : t ≤ a := by
        rw [← abs_of_pos ht_pos]
        exact ht
      exact le_trans (mul_le_mul_of_nonneg_left ht_le hx.le) hxa
    have h_mat_le : matRpow C (x * t) ≤ matRpow C' (x * t) :=
      loewner_heinz_rpow hxt0 hxt1 hC.posSemidef hCC'
    have h_qf_le : quadForm v (matRpow C (x * t)) ≤ quadForm v (matRpow C' (x * t)) :=
      quadForm_mono v h_mat_le
    have h_log_le : Real.log (quadForm v (matRpow C (x * t))) ≤
        Real.log (quadForm v (matRpow C' (x * t))) :=
      Real.log_le_log (quadForm_pos_of_posDef hv (matRpow_posDef hC (x * t))) h_qf_le
    exact div_le_div_of_nonneg_right h_log_le ht_pos.le

/-- Integral monotonicity of pure-state boundary readings under `x a ≤ 1`:
for any finite Borel measure `μ` supported on `[-a, a]`, `0 ≺ C ≤ C'` implies
`∫ K_t(v, C^x) dμ(t) ≤ ∫ K_t(v, C'^x) dμ(t)`. -/
theorem boundaryKernel_integral_power_mono {d : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hxa : x * a ≤ 1)
    (hsupp : μ (Set.Icc (-a) a)ᶜ = 0)
    {v : Fin d → ℂ} (hv : IsUnitVec v)
    {C C' : Matrix (Fin d) (Fin d) ℂ} (hC : C.PosDef) (hC' : C'.PosDef) (hCC' : C ≤ C') :
    ∫ t, boundaryKernel t v (matRpow C x) ∂μ ≤ ∫ t, boundaryKernel t v (matRpow C' x) ∂μ := by
  have h_res : μ.restrict (Set.Icc (-a) a) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have h_int1 : Integrable (fun t => boundaryKernel t v (matRpow C x)) μ := by
    have hon : IntegrableOn (fun t => boundaryKernel t v (matRpow C x)) (Set.Icc (-a) a) μ :=
      (continuous_boundaryKernel hv (matRpow_posDef hC x)).continuousOn.integrableOn_compact
        isCompact_Icc
    simpa [IntegrableOn, h_res] using hon
  have h_int2 : Integrable (fun t => boundaryKernel t v (matRpow C' x)) μ := by
    have hon : IntegrableOn (fun t => boundaryKernel t v (matRpow C' x)) (Set.Icc (-a) a) μ :=
      (continuous_boundaryKernel hv (matRpow_posDef hC' x)).continuousOn.integrableOn_compact
        isCompact_Icc
    simpa [IntegrableOn, h_res] using hon
  have hae : ∀ᵐ t ∂μ,
      boundaryKernel t v (matRpow C x) ≤ boundaryKernel t v (matRpow C' x) := by
    filter_upwards [ae_iff.mpr hsupp] with t ht
    exact boundaryKernel_power_mono hv hC hC' hCC' hx ha hxa (abs_le.mpr ht)
  exact integral_mono_ae h_int1 h_int2 hae

/-- The two-parameter sandwiched-trace power functional
`Φ_{s, q, z}(C^x, D^y) = Tr((D^(q y / (2 z)) C^(s x / z) D^(q y / (2 z)))^z)`. -/
def sandwichedPowerFunctional {d : ℕ} (s q z x y : ℝ)
    (C D : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  realTrace (matRpow
    (matRpow D (q * y / (2 * z)) * matRpow C (s * x / z) * matRpow D (q * y / (2 * z))) z)

/-- **Full-Dimensional Two-Slot Monotonicity Sufficiency for Sandwiched-Trace Functionals**:
When `a = s / z` and `b = q / z` (`s, q ≥ 0`, `z > 0`, `x, y > 0`) satisfy `x a ≤ 1` and `y b ≤ 1`,
the sandwiched-trace functional `Tr((D^(q y / (2 z)) C^(s x / z) D^(q y / (2 z)))^z)` is jointly
monotone in `(C, D)` across the full positive-definite cone `Matrix (Fin d) (Fin d) ℂ` for every
dimension `d` (without any commutativity assumption). -/
theorem sandwichedPowerFunctional_mono {d : ℕ}
    {s q z x y : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hxa : x * (s / z) ≤ 1) (hyb : y * (q / z) ≤ 1)
    {C C' D D' : Matrix (Fin d) (Fin d) ℂ}
    (hC : C.PosDef) (hC' : C'.PosDef) (hCC' : C ≤ C')
    (hD : D.PosDef) (hD' : D'.PosDef) (hDD' : D ≤ D') :
    sandwichedPowerFunctional s q z x y C D ≤ sandwichedPowerFunctional s q z x y C' D' := by
  have hsxz0 : 0 ≤ s * x / z := div_nonneg (mul_nonneg hs hx.le) hz.le
  have hsxz1 : s * x / z ≤ 1 := by
    have : s * x / z = x * (s / z) := by ring
    rwa [this]
  have hqyz0 : 0 ≤ q * y / z := div_nonneg (mul_nonneg hq hy.le) hz.le
  have hqyz1 : q * y / z ≤ 1 := by
    have : q * y / z = y * (q / z) := by ring
    rwa [this]
  have h_step1 : sandwichedPowerFunctional s q z x y C D ≤
      sandwichedPowerFunctional s q z x y C' D := by
    unfold sandwichedPowerFunctional
    let Dh := matRpow D (q * y / (2 * z))
    have hDh : Dh.PosDef := matRpow_posDef hD _
    have hC_pow : matRpow C (s * x / z) ≤ matRpow C' (s * x / z) :=
      loewner_heinz_rpow hsxz0 hsxz1 hC.posSemidef hCC'
    have h_sand : Dh * matRpow C (s * x / z) * Dh ≤ Dh * matRpow C' (s * x / z) * Dh :=
      hermitian_conj_mono hDh.isHermitian hC_pow
    exact realTrace_matRpow_mono
      (posDef_sandwich hDh.isHermitian hDh.isUnit (matRpow_posDef hC _))
      (posDef_sandwich hDh.isHermitian hDh.isUnit (matRpow_posDef hC' _))
      h_sand hz.le
  have h_swap : ∀ {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.PosDef),
      sandwichedPowerFunctional s q z x y C' E =
        realTrace (matRpow
          (matRpow C' (s * x / (2 * z)) * matRpow E (q * y / z) *
            matRpow C' (s * x / (2 * z))) z) := by
    intro E hE
    unfold sandwichedPowerFunctional
    have hEh_eq : matRpow (matRpow E (q * y / z)) (1 / 2) = matRpow E (q * y / (2 * z)) := by
      rw [matRpow_rpow hE]
      congr 1
      ring
    have hC'h_eq : matRpow (matRpow C' (s * x / z)) (1 / 2) = matRpow C' (s * x / (2 * z)) := by
      rw [matRpow_rpow hC']
      congr 1
      ring
    have h_comm := realTrace_sandwiched_rpow_comm
      (matRpow_posDef hE (q * y / z)) (matRpow_posDef hC' (s * x / z)) z
    rwa [hEh_eq, hC'h_eq] at h_comm
  have h_step2 : sandwichedPowerFunctional s q z x y C' D ≤
      sandwichedPowerFunctional s q z x y C' D' := by
    rw [h_swap hD, h_swap hD']
    let C'h := matRpow C' (s * x / (2 * z))
    have hC'h : C'h.PosDef := matRpow_posDef hC' _
    have hD_pow : matRpow D (q * y / z) ≤ matRpow D' (q * y / z) :=
      loewner_heinz_rpow hqyz0 hqyz1 hD.posSemidef hDD'
    have h_sand : C'h * matRpow D (q * y / z) * C'h ≤ C'h * matRpow D' (q * y / z) * C'h :=
      hermitian_conj_mono hC'h.isHermitian hD_pow
    exact realTrace_matRpow_mono
      (posDef_sandwich hC'h.isHermitian hC'h.isUnit (matRpow_posDef hD _))
      (posDef_sandwich hC'h.isHermitian hC'h.isUnit (matRpow_posDef hD' _))
      h_sand hz.le
  exact le_trans h_step1 h_step2

/-- Equivalent `(h, λ)` reparameterization corollary: with `h = 1 / (s x + q y)` and `λ = h s x`
(`0 < s < 1, q = 1 - s, x, y > 0, z > 0`), the condition `max(λ, 1 - λ) ≤ h z` implies `x (s / z) ≤ 1`,
`y (q / z) ≤ 1`, and full-dimensional two-slot monotonicity of `sandwichedPowerFunctional`. -/
theorem sandwichedPowerFunctional_mono_of_hz_ge_max {d : ℕ}
    {s z x y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hhz :
      let q := 1 - s
      let h := 1 / (s * x + q * y)
      let lam := h * s * x
      max lam (1 - lam) ≤ h * z)
    {C C' D D' : Matrix (Fin d) (Fin d) ℂ}
    (hC : C.PosDef) (hC' : C'.PosDef) (hCC' : C ≤ C')
    (hD : D.PosDef) (hD' : D'.PosDef) (hDD' : D ≤ D') :
    sandwichedPowerFunctional s (1 - s) z x y C D ≤
      sandwichedPowerFunctional s (1 - s) z x y C' D' := by
  let q := 1 - s
  have hq : 0 < q := sub_pos.mpr hs1
  have hden : 0 < s * x + q * y := add_pos (mul_pos hs0 hx) (mul_pos hq hy)
  let h := 1 / (s * x + q * y)
  have hh_pos : 0 < h := one_div_pos.mpr hden
  let lam := h * s * x
  have h1mlam : 1 - lam = h * q * y := by
    dsimp [lam, h]
    field_simp [hden.ne']
    ring
  have h_max : max lam (1 - lam) ≤ h * z := hhz
  have h1 : h * s * x ≤ h * z := (le_max_left _ _).trans h_max
  have h2 : h * q * y ≤ h * z := h1mlam ▸ (le_max_right _ _).trans h_max
  have hsx : s * x ≤ z := le_of_mul_le_mul_left (by simpa [mul_assoc] using h1) hh_pos
  have hqy : q * y ≤ z := le_of_mul_le_mul_left (by simpa [mul_assoc] using h2) hh_pos
  have hxa : x * (s / z) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hz]
    linarith
  have hyb : y * (q / z) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hz]
    linarith
  exact sandwichedPowerFunctional_mono hs0.le hq.le hz hx hy hxa hyb hC hC' hCC' hD hD' hDD'

/-! ## Part 2: Out-of-Range Necessity — Second-Derivative Negative Determinant Theorem -/

/-- First-order divided-difference off-diagonal kernel `(L^t - 1) / (t (L - 1))` (`t ≠ 0`),
continuously extended by `log L / (L - 1)` at `t = 0`. -/
def qubitDivDiff (L t : ℝ) : ℝ :=
  if t = 0 then Real.log L / (L - 1)
  else (L ^ t - 1) / (t * (L - 1))

lemma continuous_qubitDivDiff {L : ℝ} (hL0 : 0 < L) (hL1 : L ≠ 1) :
    Continuous (qubitDivDiff L) := by
  have hL_sub : L - 1 ≠ 0 := sub_ne_zero.mpr hL1
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    have h_deriv : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log L)) (Real.log L) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * Real.log L) (1 * Real.log L) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (Real.log L)
      have h2 := h1.exp
      simpa using h2
    have h_slope := hasDerivAt_iff_tendsto_slope_zero.mp h_deriv
    have h_div := h_slope.div_const (L - 1)
    have h_tendsto : Tendsto (qubitDivDiff L) (𝓝[≠] 0) (𝓝 (qubitDivDiff L 0)) := by
      simp only [qubitDivDiff, ↓reduceIte]
      refine h_div.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_singleton_iff] at ht
      simp only [zero_add, zero_mul, Real.exp_zero, smul_eq_mul, qubitDivDiff, ht, ↓reduceIte]
      rw [Real.rpow_def_of_pos hL0 t, mul_comm (Real.log L) t]
      field_simp [ht, hL_sub]
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.mp h_tendsto) ε hε
    rw [eventually_nhdsWithin_iff] at h1
    filter_upwards [h1] with t ht
    by_cases h0 : t = 0
    · subst h0; simpa using hε
    · exact ht h0
  · have h_num : Continuous (fun t : ℝ => L ^ t - 1) := by
      have h_eq : (fun t : ℝ => L ^ t - 1) = fun t : ℝ => Real.exp (Real.log L * t) - 1 := by
        ext t
        rw [Real.rpow_def_of_pos hL0]
      rw [h_eq]
      fun_prop
    have h_den : Continuous (fun t : ℝ => t * (L - 1)) := by fun_prop
    have h_cont : ContinuousAt (fun t : ℝ => (L ^ t - 1) / (t * (L - 1))) t₀ :=
      h_num.continuousAt.div h_den.continuousAt (mul_ne_zero ht₀ hL_sub)
    refine h_cont.congr ?_
    filter_upwards [compl_singleton_mem_nhds ht₀] with t ht
    simp only [Set.mem_compl_singleton_iff] at ht
    simp [qubitDivDiff, ht]

/-- The `2 × 2` qubit second-derivative gradient kernel matrix `B_p(L)` associated with a
pushforward spectral measure `ν` on `ℝ`, scale `L > 0`, and state weight `p ∈ (0, 1)`. -/
def qubitGradMatrix (ν : Measure ℝ) (L p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![∫ t, 1 / (1 - p + p * (L ^ t)) ∂ν,
     ∫ t, qubitDivDiff L t / (1 - p + p * (L ^ t)) ∂ν;
     ∫ t, qubitDivDiff L t / (1 - p + p * (L ^ t)) ∂ν,
     ∫ t, (L ^ (t - 1)) / (1 - p + p * (L ^ t)) ∂ν]

/-- Off-diagonal entry `b(L) = ∫ (L^t - 1) / (t (L - 1)) dν(t)` of the `p ↓ 0` boundary limit. -/
def qubitGradLimitB (ν : Measure ℝ) (L : ℝ) : ℝ :=
  ∫ t, qubitDivDiff L t ∂ν

/-- Bottom-right entry `m(L) = L⁻¹ ∫ L^t dν(t)` of the `p ↓ 0` boundary limit. -/
def qubitGradLimitM (ν : Measure ℝ) (L : ℝ) : ℝ :=
  L⁻¹ * ∫ t, L ^ t ∂ν

/-- The `p ↓ 0` boundary gradient limit matrix `![![1, b(L)], ![b(L), m(L)]]`. -/
def qubitGradLimitMatrix (ν : Measure ℝ) (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, qubitGradLimitB ν L;
     qubitGradLimitB ν L, qubitGradLimitM ν L]

lemma det_qubitGradLimitMatrix (ν : Measure ℝ) (L : ℝ) :
    (qubitGradLimitMatrix ν L).det = qubitGradLimitM ν L - (qubitGradLimitB ν L) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [qubitGradLimitMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma exp_div_sub_one_ge {S u X : ℝ} (hS : 1 ≤ S) (hX : 0 ≤ X) (hu : |u| ≤ X) :
    Real.exp (-X) * Real.exp (u * S) ≤
      if u = 0 then S else (Real.exp (u * S) - 1) / u := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · simp only [hu_neg.ne, ↓reduceIte]
    let s := -u
    have hs_pos : 0 < s := neg_pos.mpr hu_neg
    have h_sS : -s * S ≤ -s := by nlinarith
    have h_exp_le : Real.exp (-s * S) ≤ Real.exp (-s) := Real.exp_le_exp.mpr h_sS
    have h_add : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have h_mul : Real.exp (-s) * s ≤ 1 - Real.exp (-s * S) := by
      have h1 : Real.exp (-s) * s ≤ Real.exp (-s) * (Real.exp s - 1) :=
        mul_le_mul_of_nonneg_left h_add (Real.exp_pos _).le
      have h2 : Real.exp (-s) * (Real.exp s - 1) = 1 - Real.exp (-s) := by
        rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith
    have h_quot : (Real.exp (u * S) - 1) / u = (1 - Real.exp (-s * S)) / s := by
      dsimp [s]
      field_simp [hu_neg.ne]
      ring
    rw [h_quot, le_div_iff₀ hs_pos, ← Real.exp_add]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hs_pos.le) h_mul
    dsimp [s] at h_sS
    linarith
  · simp only [↓reduceIte, zero_mul, Real.exp_zero, mul_one]
    exact le_trans (Real.exp_le_one_iff.mpr (by linarith)) hS
  · simp only [hu_pos.ne', ↓reduceIte]
    have hu_le : u ≤ X := by
      rw [← abs_of_pos hu_pos]
      exact hu
    have h_uS : 0 ≤ u * (S - 1) := mul_nonneg hu_pos.le (by linarith)
    have h_exp1 : 1 ≤ Real.exp (u * (S - 1)) := Real.one_le_exp h_uS
    have h_add : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have h_mul : Real.exp (u * (S - 1)) * u ≤ Real.exp (u * S) - 1 := by
      have h1 : Real.exp (u * (S - 1)) * u ≤ Real.exp (u * (S - 1)) * (Real.exp u - 1) :=
        mul_le_mul_of_nonneg_left h_add (Real.exp_pos _).le
      have h2 : Real.exp (u * (S - 1)) * (Real.exp u - 1) =
          Real.exp (u * S) - Real.exp (u * (S - 1)) := by
        rw [mul_sub, ← Real.exp_add, mul_one]
        congr 2
        ring
      linarith
    rw [le_div_iff₀ hu_pos, ← Real.exp_add]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hu_pos.le) h_mul
    linarith

/-- Pointwise lower bound on the divided-difference kernel: for `L > 0` with `|log L| ≥ 1` and
`|t| ≤ X` (`X ≥ 0`), `qubitDivDiff L t ≥ e^(-X) L^t / |L - 1|`. -/
lemma qubitDivDiff_lower_bound {L t X : ℝ} (hL0 : 0 < L) (hlog : 1 ≤ |Real.log L|)
    (hX : 0 ≤ X) (ht : |t| ≤ X) :
    Real.exp (-X) * (L ^ t) / |L - 1| ≤ qubitDivDiff L t := by
  let R := Real.log L
  have hL_eq : L = Real.exp R := (Real.exp_log hL0).symm
  have hLt_eq : L ^ t = Real.exp (t * R) := by
    rw [Real.rpow_def_of_pos hL0 t, mul_comm]
  rcases le_abs.mp hlog with hR_ge1 | hR_le_neg1
  · have hL_gt1 : 1 < L := by
      rw [hL_eq]
      exact Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one hR_ge1)
    have h_abs_L : |L - 1| = L - 1 := abs_of_pos (sub_pos.mpr hL_gt1)
    have h_base := exp_div_sub_one_ge hR_ge1 hX ht
    rw [hLt_eq, h_abs_L]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte, qubitDivDiff] at h_base ⊢
      exact div_le_div_of_nonneg_right h_base (sub_pos.mpr hL_gt1).le
    · simp only [ht0, ↓reduceIte, qubitDivDiff] at h_base ⊢
      rw [hLt_eq, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right h_base (sub_pos.mpr hL_gt1).le
  · have hL_lt1 : L < 1 := by
      rw [hL_eq]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have h_abs_L : |L - 1| = -(L - 1) := abs_of_neg (sub_neg.mpr hL_lt1)
    have h_nt : |-t| ≤ X := by rwa [abs_neg]
    have h_base := exp_div_sub_one_ge hR_le_neg1 hX h_nt
    have h_prod : (-t) * (-R) = t * R := by ring
    rw [h_prod] at h_base
    rw [hLt_eq, h_abs_L]
    have h1mL_pos : 0 < -(L - 1) := neg_pos.mpr (sub_neg.mpr hL_lt1)
    by_cases ht0 : t = 0
    · subst ht0
      simp only [neg_zero, ↓reduceIte, qubitDivDiff] at h_base ⊢
      have h_div := div_le_div_of_nonneg_right h_base h1mL_pos.le
      have h_rhs : (-R) / -(L - 1) = R / (L - 1) := by
        field_simp [h1mL_pos.ne', (sub_neg.mpr hL_lt1).ne]
      rwa [h_rhs] at h_div
    · have hnt0 : -t ≠ 0 := neg_ne_zero.mpr ht0
      simp only [hnt0, ht0, ↓reduceIte, qubitDivDiff] at h_base ⊢
      rw [hLt_eq]
      have h_div := div_le_div_of_nonneg_right h_base h1mL_pos.le
      have h_rhs : ((Real.exp (t * R) - 1) / (-t)) / -(L - 1) =
          (Real.exp (t * R) - 1) / (t * (L - 1)) := by
        field_simp [ht0, hnt0, h1mL_pos.ne', (sub_neg.mpr hL_lt1).ne]
      rwa [h_rhs] at h_div

/-- **Gradient Limit Ratio Inequality (`b(L)^2 / m(L) ≥ e^(-2 X) L^2 m(L) / (L - 1)^2`)**:
For any Borel probability measure `ν` supported on `[-X, X]` (`X ≥ 0`) and any `L > 0` with
`|log L| ≥ 1`, `m(L) > 0` and `(b(L))^2 / m(L) ≥ e^(-2 X) L^2 m(L) / (L - 1)^2`. -/
theorem qubitGradLimit_ratio_lower_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X L : ℝ} (hX : 0 ≤ X) (hsupp : ν (Set.Icc (-X) X)ᶜ = 0)
    (hL0 : 0 < L) (hlog : 1 ≤ |Real.log L|) :
    0 < qubitGradLimitM ν L ∧
      Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) / ((L - 1) ^ 2) ≤
        (qubitGradLimitB ν L) ^ 2 / qubitGradLimitM ν L := by
  have hL1 : L ≠ 1 := by
    intro h1
    rw [h1, Real.log_one, abs_zero] at hlog
    linarith
  have h_res : ν.restrict (Set.Icc (-X) X) = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have h_int_of_cont : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f ν := by
    intro f hf
    have hon : IntegrableOn f (Set.Icc (-X) X) ν := hf.continuousOn.integrableOn_compact isCompact_Icc
    simpa [IntegrableOn, h_res] using hon
  have hLt_cont : Continuous (fun t : ℝ => L ^ t) := by
    have h_eq : (fun t : ℝ => L ^ t) = fun t : ℝ => Real.exp (Real.log L * t) := by
      ext t; rw [Real.rpow_def_of_pos hL0]
    rw [h_eq]; fun_prop
  have hLt_int : Integrable (fun t : ℝ => L ^ t) ν := h_int_of_cont hLt_cont
  have hdiv_int : Integrable (qubitDivDiff L) ν := h_int_of_cont (continuous_qubitDivDiff hL0 hL1)
  have h_min_pos : 0 < Real.exp (-|Real.log L| * X) := Real.exp_pos _
  have h_int_Lt_pos : 0 < ∫ t, L ^ t ∂ν := by
    have hae : ∀ᵐ t ∂ν, Real.exp (-|Real.log L| * X) ≤ L ^ t := by
      filter_upwards [ae_iff.mpr hsupp] with t ht
      rw [Real.rpow_def_of_pos hL0]
      refine Real.exp_le_exp.mpr ?_
      have h1 : |Real.log L * t| ≤ |Real.log L| * X := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
      linarith [(abs_le.mp h1).1]
    have h_le := integral_mono_ae (integrable_const _) hLt_int hae
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h_le
    exact lt_of_lt_of_le h_min_pos h_le
  have hm_pos : 0 < qubitGradLimitM ν L := mul_pos (inv_pos.mpr hL0) h_int_Lt_pos
  refine ⟨hm_pos, ?_⟩
  have hae_b : ∀ᵐ t ∂ν, Real.exp (-X) * (L ^ t) / |L - 1| ≤ qubitDivDiff L t := by
    filter_upwards [ae_iff.mpr hsupp] with t ht
    exact qubitDivDiff_lower_bound hL0 hlog hX (abs_le.mpr ht)
  have h_b_ge : (Real.exp (-X) / |L - 1|) * (∫ t, L ^ t ∂ν) ≤ qubitGradLimitB ν L := by
    have h_fn_eq : (fun t : ℝ => Real.exp (-X) * (L ^ t) / |L - 1|) =
        fun t : ℝ => (Real.exp (-X) / |L - 1|) * (L ^ t) := by
      ext t; ring
    have h_le := integral_mono_ae (h_fn_eq ▸ hLt_int.const_mul _) hdiv_int hae_b
    rw [h_fn_eq, integral_const_mul] at h_le
    exact h_le
  have h_int_eq : ∫ t, L ^ t ∂ν = L * qubitGradLimitM ν L := by
    unfold qubitGradLimitM
    rw [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul]
  rw [h_int_eq] at h_b_ge
  have h_lhs_pos : 0 ≤ (Real.exp (-X) / |L - 1|) * (L * qubitGradLimitM ν L) :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le (abs_nonneg _)) (mul_pos hL0 hm_pos).le
  have h_sq : ((Real.exp (-X) / |L - 1|) * (L * qubitGradLimitM ν L)) ^ 2 ≤
      (qubitGradLimitB ν L) ^ 2 :=
    pow_le_pow_left₀ h_lhs_pos h_b_ge 2
  have h_div := div_le_div_of_nonneg_right h_sq hm_pos.le
  refine le_trans ?_ h_div
  have h_abs_sq : |L - 1| ^ 2 = (L - 1) ^ 2 := sq_abs (L - 1)
  have h_exp_sq : Real.exp (-X) ^ 2 = Real.exp (-2 * X) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hL_sub_ne : (L - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hL1)
  have h_simp : ((Real.exp (-X) / |L - 1|) * (L * qubitGradLimitM ν L)) ^ 2 / qubitGradLimitM ν L =
      Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) / ((L - 1) ^ 2) := by
    calc
      ((Real.exp (-X) / |L - 1|) * (L * qubitGradLimitM ν L)) ^ 2 / qubitGradLimitM ν L
          = (Real.exp (-X) ^ 2 / |L - 1| ^ 2) * (L ^ 2 * (qubitGradLimitM ν L) ^ 2) /
              qubitGradLimitM ν L := by ring
      _ = Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) / ((L - 1) ^ 2) := by
            rw [h_exp_sq, h_abs_sq]
            field_simp [hm_pos.ne', hL_sub_ne]
  rw [h_simp]

private lemma one_lt_log_four : 1 < Real.log 4 := by
  have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have h2 : (2 / 3 : ℝ) ^ 3 ≤ (Real.exp (-1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h1 3
  have h3 : (Real.exp (-1 / 3 : ℝ)) ^ 3 = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h3, Real.exp_neg] at h2
  have h_exp1 : Real.exp 1 ≤ 27 / 8 := by
    have h8 : (8 / 27 : ℝ) ≤ (Real.exp 1)⁻¹ := by norm_num at h2 ⊢; exact h2
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul := mul_le_mul_of_nonneg_right h8 he_pos.le
    rw [inv_mul_cancel₀ he_pos.ne'] at hmul
    linarith
  have h_lt4 : Real.exp 1 < 4 := lt_of_le_of_lt h_exp1 (by norm_num)
  have h_log := Real.log_lt_log (Real.exp_pos 1) h_lt4
  rwa [Real.log_exp] at h_log

/-- Continuity of `det (qubitGradMatrix ν L p)` as `p ↓ 0`: for any Borel probability measure `ν`
supported on `[-X, X]` (`X ≥ 0`) and any `L > 0` (`L ≠ 1`),
`Tendsto (fun p => (qubitGradMatrix ν L p).det) (𝓝[>] 0) (𝓝 (qubitGradLimitMatrix ν L).det)`. -/
lemma tendsto_det_qubitGradMatrix_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X L : ℝ} (_hX : 0 ≤ X) (hsupp : ν (Set.Icc (-X) X)ᶜ = 0)
    (hL0 : 0 < L) (hL1 : L ≠ 1) :
    Tendsto (fun p : ℝ => (qubitGradMatrix ν L p).det) (𝓝[>] (0 : ℝ))
      (𝓝 ((qubitGradLimitMatrix ν L).det)) := by
  have h_res : ν.restrict (Set.Icc (-X) X) = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  have hLt_cont : Continuous (fun t : ℝ => L ^ t) := by
    have h_eq : (fun t : ℝ => L ^ t) = fun t : ℝ => Real.exp (Real.log L * t) := by
      ext t; rw [Real.rpow_def_of_pos hL0]
    rw [h_eq]; fun_prop
  have h_int_of_cont : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f ν := by
    intro f hf
    have hon : IntegrableOn f (Set.Icc (-X) X) ν := hf.continuousOn.integrableOn_compact isCompact_Icc
    simpa [IntegrableOn, h_res] using hon
  have h_conv_entry : ∀ {g : ℝ → ℝ}, Continuous g →
      Tendsto (fun p : ℝ => ∫ t, g t / (1 - p + p * (L ^ t)) ∂ν)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ t, g t ∂ν)) := by
    intro g hg
    obtain ⟨B_g, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-X) X) hg.continuousOn
    let M_L : ℝ := Real.exp (|Real.log L| * X)
    let C_lip : ℝ := 2 * (max B_g 0) * (1 + M_L)
    have hC_nn : 0 ≤ C_lip := by positivity
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_rad : 0 < min (1 / 2 : ℝ) (ε / (C_lip + 1)) := lt_min (by norm_num) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT h_rad] with p hp
    have hp0 : 0 < p := hp.1
    have hp_half : p < 1 / 2 := lt_of_lt_of_le hp.2 (min_le_left _ _)
    have hp_eps : p < ε / (C_lip + 1) := lt_of_lt_of_le hp.2 (min_le_right _ _)
    have h_den_gt : ∀ t : ℝ, 1 / 2 < 1 - p + p * (L ^ t) := by
      intro t
      have : 0 < p * (L ^ t) := mul_pos hp0 (Real.rpow_pos_of_pos hL0 t)
      linarith
    have h_gp_cont : Continuous (fun t : ℝ => g t / (1 - p + p * (L ^ t))) := by
      have h_den_cont : Continuous (fun t : ℝ => 1 - p + p * (L ^ t)) :=
        continuous_const.add (continuous_const.mul hLt_cont)
      exact hg.div h_den_cont fun t => (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (h_den_gt t)).ne'
    have h_gp_int : Integrable (fun t : ℝ => g t / (1 - p + p * (L ^ t))) ν :=
      h_int_of_cont h_gp_cont
    have h_g_int : Integrable g ν := h_int_of_cont hg
    rw [Real.dist_eq, ← integral_sub h_gp_int h_g_int]
    have h_norm_int := norm_integral_le_integral_norm
      (μ := ν) (fun t : ℝ => g t / (1 - p + p * (L ^ t)) - g t)
    rw [Real.norm_eq_abs] at h_norm_int
    have hae_bound : ∀ᵐ t ∂ν,
        ‖g t / (1 - p + p * (L ^ t)) - g t‖ ≤ p * C_lip := by
      filter_upwards [ae_iff.mpr hsupp] with t ht
      rw [Real.norm_eq_abs]
      have hden_pos : 0 < 1 - p + p * (L ^ t) :=
        lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (h_den_gt t)
      have h_diff_eq : g t / (1 - p + p * (L ^ t)) - g t =
          (g t * (p * (1 - L ^ t))) / (1 - p + p * (L ^ t)) := by
        field_simp [hden_pos.ne']
        ring
      rw [h_diff_eq, abs_div, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos hden_pos]
      have h_gt_le : |g t| ≤ max B_g 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hBg t ht) (le_max_left _ _)
      have h_Lt_le : L ^ t ≤ M_L := by
        rw [Real.rpow_def_of_pos hL0]
        refine Real.exp_le_exp.mpr ?_
        have h1 : |Real.log L * t| ≤ |Real.log L| * X := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
        exact (abs_le.mp h1).2
      have h_1mLt : |1 - L ^ t| ≤ 1 + M_L := by
        have h1 := abs_sub (1 : ℝ) (L ^ t)
        have h2 : |L ^ t| = L ^ t := abs_of_pos (Real.rpow_pos_of_pos hL0 t)
        rw [abs_one, h2] at h1
        linarith
      have h_num_le : |g t| * (p * |1 - L ^ t|) ≤ (max B_g 0) * (p * (1 + M_L)) :=
        mul_le_mul h_gt_le (mul_le_mul_of_nonneg_left h_1mLt hp0.le) (by positivity)
          (le_max_right _ _)
      have h_div_le : (|g t| * (p * |1 - L ^ t|)) / (1 - p + p * (L ^ t)) ≤
          ((max B_g 0) * (p * (1 + M_L))) / (1 / 2) := by
        exact le_trans (div_le_div_of_nonneg_right h_num_le hden_pos.le)
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) (h_den_gt t).le)
      have h_eq_rhs : ((max B_g 0) * (p * (1 + M_L))) / (1 / 2) = p * C_lip := by
        dsimp [C_lip]
        ring
      rwa [h_eq_rhs] at h_div_le
    have h_int_le := integral_mono_ae (h_gp_int.sub h_g_int).norm (integrable_const _) hae_bound
    dsimp only [Pi.sub_apply] at h_int_le
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h_int_le
    have h_p_lt : p * (C_lip + 1) < ε := (lt_div_iff₀ (by positivity)).mp hp_eps
    linarith
  have h11 := h_conv_entry (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h11
  have h12 := h_conv_entry (continuous_qubitDivDiff hL0 hL1)
  have h_Lt1_cont : Continuous (fun t : ℝ => L ^ (t - 1)) := by
    have h_eq : (fun t : ℝ => L ^ (t - 1)) = fun t : ℝ => L⁻¹ * (L ^ t) := by
      ext t
      rw [Real.rpow_sub hL0, Real.rpow_one, div_eq_inv_mul]
    rw [h_eq]
    exact continuous_const.mul hLt_cont
  have h22 := h_conv_entry h_Lt1_cont
  have h22_target : ∫ t, L ^ (t - 1) ∂ν = qubitGradLimitM ν L := by
    have h_eq : (fun t : ℝ => L ^ (t - 1)) = fun t : ℝ => L⁻¹ * (L ^ t) := by
      ext t
      rw [Real.rpow_sub hL0, Real.rpow_one, div_eq_inv_mul]
    rw [h_eq, integral_const_mul]
    rfl
  rw [h22_target] at h22
  have h_det_eq : (fun p : ℝ => (qubitGradMatrix ν L p).det) =
      fun p : ℝ =>
        (∫ t, 1 / (1 - p + p * (L ^ t)) ∂ν) * (∫ t, (L ^ (t - 1)) / (1 - p + p * (L ^ t)) ∂ν) -
        (∫ t, qubitDivDiff L t / (1 - p + p * (L ^ t)) ∂ν) ^ 2 := by
    ext p
    rw [Matrix.det_fin_two]
    simp only [qubitGradMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sq]
  rw [h_det_eq, det_qubitGradLimitMatrix]
  have h_lim := (h11.mul h22).sub (h12.pow 2)
  simpa [one_mul, qubitGradLimitB] using h_lim

/-- Equivalence between `μ_P` having positive mass outside `[-1/x, 1/x]` and its pushforward
`ν = (t ↦ x t)_* μ_P` (`x > 0`) having positive mass on `(1, ∞)` or `(-∞, -1)`. -/
lemma out_of_range_pushforward_iff {μ_P : Measure ℝ} {x : ℝ} (hx : 0 < x) :
    let ν := μ_P.map (fun t : ℝ => x * t)
    0 < μ_P {t : ℝ | 1 / x < |t|} ↔
      0 < ν (Set.Ioi (1 : ℝ)) ∨ 0 < ν (Set.Iio (-1 : ℝ)) := by
  intro ν
  have hm : Measurable (fun t : ℝ => x * t) := by fun_prop
  have h_set_eq : {t : ℝ | 1 / x < |t|} =
      (fun t : ℝ => x * t) ⁻¹' (Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ)) := by
    ext t
    simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
    have h1 : 1 / x < |t| ↔ 1 < x * |t| := by
      rw [div_lt_iff₀ hx, mul_comm]
    have h2 : x * |t| = |x * t| := by
      rw [abs_mul, abs_of_pos hx]
    rw [h1, h2, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have h_disj : Disjoint (Set.Ioi (1 : ℝ)) (Set.Iio (-1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_Ioi, Set.mem_Iio] at hu1 hu2
    linarith
  have h_meas_u : MeasurableSet (Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ)) :=
    measurableSet_Ioi.union measurableSet_Iio
  have h_map : ν (Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ)) =
      μ_P {t : ℝ | 1 / x < |t|} := by
    rw [Measure.map_apply hm h_meas_u, h_set_eq]
  rw [← h_map, measure_union h_disj measurableSet_Iio]
  simp only [pos_iff_ne_zero, Ne, add_eq_zero, not_and_or]

/-- **General Out-of-Range Dyadic Negative Determinant Theorem**:
For any compactly supported Borel probability measure `μ_P` on `[-M, M]` (`M ≥ 0`) and `x > 0`
whose pushforward `ν = (t ↦ x t)_* μ_P` assigns strictly positive mass to `(1, ∞)` or `(-∞, -1)`,
there exists a nonzero integer `n ∈ ℤ` (`n ≠ 0`) such that at `L = 2^n`:
1. `(qubitGradLimitB ν L)^2 > qubitGradLimitM ν L` (equivalently `det (qubitGradLimitMatrix ν L) < 0`);
2. There exists `K₀ ≥ 1` such that for every integer `k ≥ K₀`, at the rational state parameter
   `p = 1 / (1 + k^2)`, `det (qubitGradMatrix ν (2^n) p) < 0`. -/
theorem out_of_range_exists_dyadic_negative_det
    {μ_P : Measure ℝ} [IsProbabilityMeasure μ_P]
    {M x : ℝ} (hM : 0 ≤ M) (hx : 0 < x)
    (hsupp : μ_P (Set.Icc (-M) M)ᶜ = 0)
    (hout :
      let ν := μ_P.map (fun t : ℝ => x * t)
      0 < ν (Set.Ioi (1 : ℝ)) ∨ 0 < ν (Set.Iio (-1 : ℝ))) :
    let ν := μ_P.map (fun t : ℝ => x * t)
    ∃ n : ℤ, n ≠ 0 ∧
      qubitGradLimitM ν ((2 : ℝ) ^ n) < (qubitGradLimitB ν ((2 : ℝ) ^ n)) ^ 2 ∧
      (qubitGradLimitMatrix ν ((2 : ℝ) ^ n)).det < 0 ∧
      ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
        (qubitGradMatrix ν ((2 : ℝ) ^ n) (1 / (1 + (k : ℝ) ^ 2))).det < 0 := by
  intro ν
  have hm_map : Measurable (fun t : ℝ => x * t) := by fun_prop
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hm_map MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let X := x * M
  have hX : 0 ≤ X := mul_nonneg hx.le hM
  have hsupp_ν : ν (Set.Icc (-X) X)ᶜ = 0 := by
    rw [Measure.map_apply hm_map measurableSet_Icc.compl]
    have h_sub : (fun t : ℝ => x * t) ⁻¹' (Set.Icc (-X) X)ᶜ ⊆ (Set.Icc (-M) M)ᶜ := by
      intro t ht hmem
      exact ht ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩
    exact measure_mono_null h_sub hsupp
  have h_res_ν : ν.restrict (Set.Icc (-X) X) = ν :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp_ν)
  have h_int_ν : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f ν := by
    intro f hf
    have hon : IntegrableOn f (Set.Icc (-X) X) ν := hf.continuousOn.integrableOn_compact isCompact_Icc
    simpa [IntegrableOn, h_res_ν] using hon
  -- Step 1: Construct `n : ℤ` (`n ≠ 0`) with `L = 2^n` (`|log L| ≥ 1`) and `b(L)^2 > m(L)`
  have h_exists_n : ∃ n : ℤ, n ≠ 0 ∧
      1 ≤ |Real.log ((2 : ℝ) ^ n)| ∧
      qubitGradLimitM ν ((2 : ℝ) ^ n) < (qubitGradLimitB ν ((2 : ℝ) ^ n)) ^ 2 := by
    rcases hout with h_pos_side | h_neg_side
    · -- Positive overflow: `ν((1, ∞)) > 0`
      have h_union : Set.Ioi (1 : ℝ) = ⋃ j : ℕ, Set.Ici (1 + 1 / ((j : ℝ) + 1)) := by
        ext u
        simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
        constructor
        · intro hu
          obtain ⟨j, hj⟩ := exists_nat_gt (1 / (u - 1))
          refine ⟨j, ?_⟩
          have hu1 : 0 < u - 1 := sub_pos.mpr hu
          have h1 : 1 / ((j : ℝ) + 1) < u - 1 := by
            rw [div_lt_iff₀ (by positivity)]
            have : 1 < (u - 1) * (j : ℝ) :=
              (div_lt_iff₀ hu1).mp hj |>.trans_eq (mul_comm _ _)
            linarith
          linarith
        · rintro ⟨j, hj⟩
          have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          linarith
      have hex_j : ∃ j : ℕ, 0 < ν (Set.Ici (1 + 1 / ((j : ℝ) + 1))) := by
        by_contra h_all
        have h_all' : ∀ j : ℕ, ν (Set.Ici (1 + 1 / ((j : ℝ) + 1))) ≤ 0 :=
          fun j => le_of_not_gt fun h => h_all ⟨j, h⟩
        have h_null : ν (Set.Ioi (1 : ℝ)) = 0 := by
          rw [h_union]
          exact measure_iUnion_null fun j => nonpos_iff_eq_zero.mp (h_all' j)
        exact h_pos_side.ne' h_null
      obtain ⟨j, hj_pos⟩ := hex_j
      let ε := 1 / ((j : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let c := (ν (Set.Ici (1 + ε))).toReal
      have hc : 0 < c := ENNReal.toReal_pos hj_pos.ne' (measure_ne_top ν _)
      let α := ε * Real.log 2
      have hα : 0 < α := mul_pos hε (Real.log_pos one_lt_two)
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((2 * X - Real.log c + 1) / α)
      let m : ℕ := max 2 m₁
      have hm_ge2 : 2 ≤ m := le_max_left 2 m₁
      have hm_α : 2 * X - Real.log c + 1 < (m : ℝ) * α := by
        have h1 : (2 * X - Real.log c + 1) / α < (m : ℝ) :=
          lt_of_lt_of_le hm₁ (Nat.cast_le.mpr (le_max_right 2 m₁))
        exact (div_lt_iff₀ hα).mp h1
      let n : ℤ := (m : ℤ)
      have hn_ne : n ≠ 0 := by omega
      let L : ℝ := (2 : ℝ) ^ n
      have hL_eq : L = (2 : ℝ) ^ m := zpow_natCast (2 : ℝ) m
      have hL0 : 0 < L := by positivity
      have hL_ge4 : 4 ≤ L := by
        rw [hL_eq]
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge2
      have hlog_gt1 : 1 < Real.log L :=
        lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) hL_ge4)
      have hlog_abs : 1 ≤ |Real.log L| := le_trans hlog_gt1.le (le_abs_self _)
      obtain ⟨hm_pos, h_ratio⟩ := qubitGradLimit_ratio_lower_bound hX hsupp_ν hL0 hlog_abs
      -- Lower bound `m(L) ≥ c * L^ε`
      have h_mL_ge : c * (L ^ ε) ≤ qubitGradLimitM ν L := by
        have h_m_eq : qubitGradLimitM ν L = ∫ t, L ^ (t - 1) ∂ν := by
          unfold qubitGradLimitM
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [Real.rpow_sub hL0, Real.rpow_one, div_eq_inv_mul]
        rw [h_m_eq]
        have hLt1_cont : Continuous (fun t : ℝ => L ^ (t - 1)) := by
          have heq : (fun t : ℝ => L ^ (t - 1)) =
              fun t : ℝ => Real.exp (Real.log L * (t - 1)) := by
            ext t; rw [Real.rpow_def_of_pos hL0]
          rw [heq]; fun_prop
        have h_ind_le : Set.indicator (Set.Ici (1 + ε)) (fun _ => L ^ ε) ≤
            fun t : ℝ => L ^ (t - 1) := by
          intro t
          by_cases ht : t ∈ Set.Ici (1 + ε)
          · rw [Set.indicator_of_mem ht]
            simp only [Set.mem_Ici] at ht
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          · rw [Set.indicator_of_notMem ht]
            exact (Real.rpow_pos_of_pos hL0 _).le
        have h_ind_int : Integrable (Set.indicator (Set.Ici (1 + ε)) (fun _ => L ^ ε)) ν :=
          (integrable_const (L ^ ε)).indicator measurableSet_Ici
        have h_le := integral_mono h_ind_int (h_int_ν hLt1_cont) h_ind_le
        rw [integral_indicator measurableSet_Ici, setIntegral_const, Measure.real,
          smul_eq_mul] at h_le
        exact h_le
      have h_cLeps_gt : Real.exp (2 * X) < c * (L ^ ε) := by
        have hLeps : L ^ ε = Real.exp ((m : ℝ) * α) := by
          rw [Real.rpow_def_of_pos hL0, hL_eq, Real.log_pow]
          congr 1
          dsimp [α]
          ring
        rw [← Real.exp_log hc, hLeps, ← Real.exp_add]
        exact Real.exp_lt_exp.mpr (by linarith)
      have h_L_frac : 1 ≤ L ^ 2 / (L - 1) ^ 2 := by
        rw [one_le_div (by nlinarith)]
        nlinarith
      have h_ratio_gt1 : 1 < (qubitGradLimitB ν L) ^ 2 / qubitGradLimitM ν L := by
        have h_lhs_gt : 1 < Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) / ((L - 1) ^ 2) := by
          have h_rearr : Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) / ((L - 1) ^ 2) =
              (L ^ 2 / (L - 1) ^ 2) * (Real.exp (-2 * X) * qubitGradLimitM ν L) := by ring
          rw [h_rearr]
          have h1 : Real.exp (-2 * X) * Real.exp (2 * X) <
              Real.exp (-2 * X) * qubitGradLimitM ν L :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le h_cLeps_gt h_mL_ge) (Real.exp_pos _)
          rw [← Real.exp_add, (by ring : -2 * X + 2 * X = 0), Real.exp_zero] at h1
          nlinarith
        exact lt_of_lt_of_le h_lhs_gt h_ratio
      exact ⟨n, hn_ne, hlog_abs, (one_lt_div hm_pos).mp h_ratio_gt1⟩
    · -- Negative overflow: `ν((-∞, -1)) > 0`
      have h_union : Set.Iio (-1 : ℝ) = ⋃ j : ℕ, Set.Iic (-1 - 1 / ((j : ℝ) + 1)) := by
        ext u
        simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
        constructor
        · intro hu
          obtain ⟨j, hj⟩ := exists_nat_gt (1 / (-1 - u))
          refine ⟨j, ?_⟩
          have hu1 : 0 < -1 - u := by linarith
          have h1 : 1 / ((j : ℝ) + 1) < -1 - u := by
            rw [div_lt_iff₀ (by positivity)]
            have : 1 < (-1 - u) * (j : ℝ) :=
              (div_lt_iff₀ hu1).mp hj |>.trans_eq (mul_comm _ _)
            linarith
          linarith
        · rintro ⟨j, hj⟩
          have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          linarith
      have hex_j : ∃ j : ℕ, 0 < ν (Set.Iic (-1 - 1 / ((j : ℝ) + 1))) := by
        by_contra h_all
        have h_all' : ∀ j : ℕ, ν (Set.Iic (-1 - 1 / ((j : ℝ) + 1))) ≤ 0 :=
          fun j => le_of_not_gt fun h => h_all ⟨j, h⟩
        have h_null : ν (Set.Iio (-1 : ℝ)) = 0 := by
          rw [h_union]
          exact measure_iUnion_null fun j => nonpos_iff_eq_zero.mp (h_all' j)
        exact h_neg_side.ne' h_null
      obtain ⟨j, hj_pos⟩ := hex_j
      let ε := 1 / ((j : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let c := (ν (Set.Iic (-1 - ε))).toReal
      have hc : 0 < c := ENNReal.toReal_pos hj_pos.ne' (measure_ne_top ν _)
      let α := ε * Real.log 2
      have hα : 0 < α := mul_pos hε (Real.log_pos one_lt_two)
      obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((2 * X - Real.log c + 1) / α)
      let m : ℕ := max 2 m₁
      have hm_ge2 : 2 ≤ m := le_max_left 2 m₁
      have hm_α : 2 * X - Real.log c + 1 < (m : ℝ) * α := by
        have h1 : (2 * X - Real.log c + 1) / α < (m : ℝ) :=
          lt_of_lt_of_le hm₁ (Nat.cast_le.mpr (le_max_right 2 m₁))
        exact (div_lt_iff₀ hα).mp h1
      let n : ℤ := -(m : ℤ)
      have hn_ne : n ≠ 0 := by omega
      let L : ℝ := (2 : ℝ) ^ n
      have hL_eq : L = ((2 : ℝ) ^ m)⁻¹ := by
        dsimp [L, n]
        rw [_root_.zpow_neg, zpow_natCast]
      have hL0 : 0 < L := by positivity
      have h2m_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge2
      have hL_le_quarter : L ≤ 1 / 4 := by
        rw [hL_eq, one_div]
        exact inv_anti₀ (by norm_num) h2m_ge4
      have hlog_L : Real.log L = -((m : ℝ) * Real.log 2) := by
        rw [hL_eq, Real.log_inv, Real.log_pow]
      have hlog_abs : 1 ≤ |Real.log L| := by
        have h1 : 1 < Real.log ((2 : ℝ) ^ m) :=
          lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) h2m_ge4)
        rw [hL_eq, Real.log_inv, abs_neg]
        exact le_trans h1.le (le_abs_self _)
      obtain ⟨hm_pos, h_ratio⟩ := qubitGradLimit_ratio_lower_bound hX hsupp_ν hL0 hlog_abs
      -- Lower bound `L^2 * m(L) = ∫ L^(t + 1) dν ≥ c * L^(-ε)`
      have h_L2m_ge : c * (L ^ (-ε)) ≤ L ^ 2 * qubitGradLimitM ν L := by
        have h_eq : L ^ 2 * qubitGradLimitM ν L = ∫ t, L ^ (t + 1) ∂ν := by
          unfold qubitGradLimitM
          have hL2 : L ^ 2 * (L⁻¹ * ∫ t, L ^ t ∂ν) = L * ∫ t, L ^ t ∂ν := by
            field_simp [hL0.ne']
          rw [hL2, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [Real.rpow_add_one hL0.ne' t, mul_comm]
        rw [h_eq]
        have hLt1_cont : Continuous (fun t : ℝ => L ^ (t + 1)) := by
          have heq : (fun t : ℝ => L ^ (t + 1)) =
              fun t : ℝ => Real.exp (Real.log L * (t + 1)) := by
            ext t; rw [Real.rpow_def_of_pos hL0]
          rw [heq]; fun_prop
        have h_ind_le : Set.indicator (Set.Iic (-1 - ε)) (fun _ => L ^ (-ε)) ≤
            fun t : ℝ => L ^ (t + 1) := by
          intro t
          by_cases ht : t ∈ Set.Iic (-1 - ε)
          · rw [Set.indicator_of_mem ht]
            simp only [Set.mem_Iic] at ht
            exact Real.rpow_le_rpow_of_exponent_ge hL0 (by linarith) (by linarith)
          · rw [Set.indicator_of_notMem ht]
            exact (Real.rpow_pos_of_pos hL0 _).le
        have h_ind_int : Integrable (Set.indicator (Set.Iic (-1 - ε)) (fun _ => L ^ (-ε))) ν :=
          (integrable_const (L ^ (-ε))).indicator measurableSet_Iic
        have h_le := integral_mono h_ind_int (h_int_ν hLt1_cont) h_ind_le
        rw [integral_indicator measurableSet_Iic, setIntegral_const, Measure.real,
          smul_eq_mul] at h_le
        exact h_le
      have h_cLeps_gt : Real.exp (2 * X) < c * (L ^ (-ε)) := by
        have hLeps : L ^ (-ε) = Real.exp ((m : ℝ) * α) := by
          rw [Real.rpow_def_of_pos hL0, hlog_L]
          congr 1
          dsimp [α]
          ring
        rw [← Real.exp_log hc, hLeps, ← Real.exp_add]
        exact Real.exp_lt_exp.mpr (by linarith)
      have h_den_lt1 : (L - 1) ^ 2 ≤ 1 := by nlinarith
      have h_den_pos : 0 < (L - 1) ^ 2 := by nlinarith
      have h_ratio_gt1 : 1 < (qubitGradLimitB ν L) ^ 2 / qubitGradLimitM ν L := by
        have h1 : Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) ≤
            Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) / ((L - 1) ^ 2) :=
          le_div_self (by positivity) h_den_pos h_den_lt1
        have h2 : 1 < Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) := by
          have h_prod : Real.exp (-2 * X) * Real.exp (2 * X) <
              Real.exp (-2 * X) * (L ^ 2 * qubitGradLimitM ν L) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le h_cLeps_gt h_L2m_ge) (Real.exp_pos _)
          rwa [← Real.exp_add, (by ring : -2 * X + 2 * X = 0), Real.exp_zero] at h_prod
        exact lt_of_lt_of_le (lt_of_lt_of_le h2 h1) h_ratio
      exact ⟨n, hn_ne, hlog_abs, (one_lt_div hm_pos).mp h_ratio_gt1⟩
  obtain ⟨n, hn_ne, hlog_abs, hb2_gt_m⟩ := h_exists_n
  let L := (2 : ℝ) ^ n
  have hL0 : 0 < L := by positivity
  have hL1 : L ≠ 1 := by
    intro h1
    have hlog1 : 1 ≤ |Real.log L| := hlog_abs
    rw [h1, Real.log_one, abs_zero] at hlog1
    linarith
  have hdet_lim_neg : (qubitGradLimitMatrix ν L).det < 0 := by
    rw [det_qubitGradLimitMatrix]
    linarith
  -- Step 2: Deduce `det (qubitGradMatrix ν L p) < 0` at rational `p = 1 / (1 + k^2)` for large `k`
  have h_tendsto := tendsto_det_qubitGradMatrix_zero hX hsupp_ν hL0 hL1
  have h_ev_neg : ∀ᶠ (p : ℝ) in 𝓝[>] (0 : ℝ), (qubitGradMatrix ν L p).det < 0 :=
    h_tendsto.eventually (gt_mem_nhds hdet_lim_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev_neg
  obtain ⟨δ, hδ_pos, hδ_neg⟩ := h_ev_neg
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (1 / δ)
  let K₀ : ℕ := max 1 K₁
  refine ⟨n, hn_ne, hb2_gt_m, hdet_lim_neg, K₀, le_max_left 1 K₁, fun k hk => ?_⟩
  let p_k : ℝ := 1 / (1 + (k : ℝ) ^ 2)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr (le_trans (le_max_left 1 K₁) hk)
  have hpk_pos : 0 < p_k := by positivity
  have hpk_lt : p_k < δ := by
    have hk_gt : 1 / δ < (k : ℝ) :=
      lt_of_lt_of_le hK₁ (Nat.cast_le.mpr (le_trans (le_max_right 1 K₁) hk))
    have hden_gt : 1 / δ < 1 + (k : ℝ) ^ 2 := by nlinarith
    dsimp [p_k]
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hδ_pos).mp hden_gt
    linarith
  have hdist : dist p_k 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpk_pos]
    exact hpk_lt
  exact hδ_neg hdist hpk_pos

/-- **Explicit Mixed Negative Measure Negative Determinant Verification**:
For `μ_P = (δ_{-1} + δ_{-1/2}) / 2`, `x = 2`, `ν = (t ↦ 2 t)_* μ_P`, `L = 1 / 4`, and
`p = 1 / 101`, the exact `2 × 2` qubit gradient matrix `B_p(L)` satisfies
`det (B_p(L)) = -91809 / 13456 < 0`. -/
theorem mixed_negative_measure_det_neg :
    let μ_P : Measure ℝ :=
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 / 2 : ℝ)
    let ν : Measure ℝ := μ_P.map (fun t : ℝ => (2 : ℝ) * t)
    (qubitGradMatrix ν (1 / 4 : ℝ) (1 / 101 : ℝ)).det = -91809 / 13456 ∧
      (qubitGradMatrix ν (1 / 4 : ℝ) (1 / 101 : ℝ)).det < 0 := by
  intro μ_P ν
  have hm : Measurable (fun t : ℝ => (2 : ℝ) * t) := by fun_prop
  have hν_eq : ν =
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-2 : ℝ) +
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ) := by
    dsimp [ν, μ_P]
    rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hm (-1 : ℝ), Measure.map_dirac' hm (-1 / 2 : ℝ)]
    · norm_num
    · exact hm.aemeasurable
    · exact hm.aemeasurable
  have h_eval_int : ∀ f : ℝ → ℝ,
      ∫ t, f t ∂ν = (1 / 2 : ℝ) * f (-2) + (1 / 2 : ℝ) * f (-1) := by
    intro f
    rw [hν_eq]
    have hi1 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-2 : ℝ)) :=
      (integrable_dirac (a := (-2 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have hi2 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (a := (-1 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp [smul_eq_mul]
  have h_pow_m2 : (1 / 4 : ℝ) ^ (-2 : ℝ) = 16 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have h_pow_m3 : (1 / 4 : ℝ) ^ (-2 - 1 : ℝ) = 64 := by
    rw [show (-2 - 1 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have h_pow_m1 : (1 / 4 : ℝ) ^ (-1 : ℝ) = 4 := by
    rw [Real.rpow_neg_one]
    norm_num
  have h_pow_m1_sub : (1 / 4 : ℝ) ^ (-1 - 1 : ℝ) = 16 := by
    rw [show (-1 - 1 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have h_det : (qubitGradMatrix ν (1 / 4 : ℝ) (1 / 101 : ℝ)).det = -91809 / 13456 := by
    rw [Matrix.det_fin_two]
    simp only [qubitGradMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h_eval_int, h_eval_int, h_eval_int]
    simp only [qubitDivDiff, (by norm_num : (-2 : ℝ) ≠ 0), (by norm_num : (-1 : ℝ) ≠ 0),
      ↓reduceIte, h_pow_m2, h_pow_m3, h_pow_m1, h_pow_m1_sub]
    norm_num
  exact ⟨h_det, by rw [h_det]; norm_num⟩

/-! ## Part 3: Two Explicit Limit-Free Rational `2 × 2` Positive-Definite Rank-One Counterexamples -/

/-- Quantum root fidelity `F(P, Q) = Tr((Q^(1/2) P Q^(1/2))^(1/2))` on `Matrix (Fin d) (Fin d) ℂ`. -/
def rootFidelity {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  realTrace (matRpow (matRpow Q (1 / 2) * P * matRpow Q (1 / 2)) (1 / 2))

/-- Operator geometric mean trace `Tr(P #_{1/2} Q)` on `Matrix (Fin d) (Fin d) ℂ`. -/
def geomMeanTrace {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  realTrace (opGeomMean P Q (1 / 2))

lemma rootFidelity_sq_eq_sandwiched {d : ℕ} {C D : Matrix (Fin d) (Fin d) ℂ}
    (_hC : C.PosDef) (_hD : D.PosDef) :
    rootFidelity (matRpow C 2) D =
      sandwichedPowerFunctional (1 / 2) (1 / 2) (1 / 2) 2 1 C D := by
  unfold rootFidelity sandwichedPowerFunctional
  have h1 : (1 / 2 : ℝ) * 1 / (2 * (1 / 2)) = 1 / 2 := by norm_num
  have h2 : (1 / 2 : ℝ) * 2 / (1 / 2) = 2 := by norm_num
  rw [h1, h2]

lemma posDef_det_eq_ofReal_re_and_pos {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) :
    X.det.re = ∏ i : Fin d, hX.isHermitian.eigenvalues i ∧
      X.det = (X.det.re : ℂ) ∧
      0 < X.det.re := by
  have h_det : X.det = ((∏ i : Fin d, hX.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    have h1 := det_hermitian_cfc hX.isHermitian (fun x => x)
    rw [hermitian_cfc_id] at h1
    rw [h1, Complex.ofReal_prod]
  have h_re : X.det.re = ∏ i : Fin d, hX.isHermitian.eigenvalues i := by
    rw [h_det, Complex.ofReal_re]
  have h_pos : 0 < X.det.re := by
    rw [h_re]
    exact Finset.prod_pos fun i _ => hX.eigenvalues_pos i
  exact ⟨h_re, by rw [h_re, ← h_det], h_pos⟩

lemma posDef_realTrace_pos_two {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosDef) :
    0 < realTrace X := by
  have h1 := realTrace_hermitian_cfc hX.isHermitian (fun x => x)
  rw [hermitian_cfc_id] at h1
  rw [h1, Fin.sum_univ_two]
  exact add_pos (hX.eigenvalues_pos 0) (hX.eigenvalues_pos 1)

/-- Exact `2 × 2` spectral identity `(Tr(X^(1/2)))^2 = Tr X + 2 √(det X)` for `X ≻ 0` in
`Matrix (Fin 2) (Fin 2) ℂ`. -/
lemma sq_realTrace_matRpow_half_two {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosDef) :
    (realTrace (matRpow X (1 / 2))) ^ 2 = realTrace X + 2 * Real.sqrt X.det.re := by
  let e₀ := hX.isHermitian.eigenvalues 0
  let e₁ := hX.isHermitian.eigenvalues 1
  have he₀ : 0 < e₀ := hX.eigenvalues_pos 0
  have he₁ : 0 < e₁ := hX.eigenvalues_pos 1
  have h_trX : realTrace X = e₀ + e₁ := by
    have h1 := realTrace_hermitian_cfc hX.isHermitian (fun x => x)
    rw [hermitian_cfc_id, Fin.sum_univ_two] at h1
    exact h1
  have h_detX : X.det.re = e₀ * e₁ := by
    rw [(posDef_det_eq_ofReal_re_and_pos hX).1, Fin.prod_univ_two]
  have h_tr_half : realTrace (matRpow X (1 / 2)) = Real.sqrt e₀ + Real.sqrt e₁ := by
    rw [matRpow_eq_hermitian_cfc hX.posSemidef, realTrace_hermitian_cfc, Fin.sum_univ_two,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [h_tr_half, h_trX, h_detX, Real.sqrt_mul he₀.le]
  have hsq0 : Real.sqrt e₀ ^ 2 = e₀ := Real.sq_sqrt he₀.le
  have hsq1 : Real.sqrt e₁ ^ 2 = e₁ := Real.sq_sqrt he₁.le
  nlinarith

/-- Exact `2 × 2` closed-form matrix square root identity:
for `X ≻ 0` in `Matrix (Fin 2) (Fin 2) ℂ`,
`X^(1/2) = (Tr X + 2 √(det X))^(-1/2) • (X + √(det X) • I_2)`. -/
lemma matRpow_half_two_eq {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.PosDef) :
    let δ := Real.sqrt X.det.re
    let τ := Real.sqrt (realTrace X + 2 * δ)
    matRpow X (1 / 2) = ((1 / τ : ℝ) : ℂ) • (X + (δ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro δ τ
  let e₀ := hX.isHermitian.eigenvalues 0
  let e₁ := hX.isHermitian.eigenvalues 1
  have he₀ : 0 < e₀ := hX.eigenvalues_pos 0
  have he₁ : 0 < e₁ := hX.eigenvalues_pos 1
  have h_trX : realTrace X = e₀ + e₁ := by
    have h1 := realTrace_hermitian_cfc hX.isHermitian (fun x => x)
    rw [hermitian_cfc_id, Fin.sum_univ_two] at h1
    exact h1
  have h_detX : X.det.re = e₀ * e₁ := by
    rw [(posDef_det_eq_ofReal_re_and_pos hX).1, Fin.prod_univ_two]
  have hδ_eq : δ = Real.sqrt e₀ * Real.sqrt e₁ := by
    dsimp [δ]
    rw [h_detX, Real.sqrt_mul he₀.le]
  have hτ_eq : τ = Real.sqrt e₀ + Real.sqrt e₁ := by
    dsimp [τ]
    have h_inside : realTrace X + 2 * δ = (Real.sqrt e₀ + Real.sqrt e₁) ^ 2 := by
      rw [h_trX, hδ_eq]
      nlinarith [Real.sq_sqrt he₀.le, Real.sq_sqrt he₁.le]
    rw [h_inside, Real.sqrt_sq (by positivity)]
  have hτ_pos : 0 < τ := by
    rw [hτ_eq]
    exact add_pos (Real.sqrt_pos.mpr he₀) (Real.sqrt_pos.mpr he₁)
  have h_rhs_cfc :
      ((1 / τ : ℝ) : ℂ) • (X + (δ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        hX.isHermitian.cfc (fun x => (1 / τ) * (x + δ * 1)) := by
    conv_lhs =>
      rw [← hermitian_cfc_id hX.isHermitian, ← hermitian_cfc_one hX.isHermitian,
        hermitian_cfc_smul, hermitian_cfc_add, hermitian_cfc_smul]
  rw [matRpow_eq_hermitian_cfc hX.posSemidef, h_rhs_cfc]
  refine hermitian_cfc_congr hX.isHermitian fun i => ?_
  rw [← Real.sqrt_eq_rpow]
  fin_cases i
  · change Real.sqrt e₀ = (1 / τ) * (e₀ + δ * 1)
    rw [hδ_eq, hτ_eq]
    have hsq0 : Real.sqrt e₀ * Real.sqrt e₀ = e₀ := Real.mul_self_sqrt he₀.le
    have hne : Real.sqrt e₀ + Real.sqrt e₁ ≠ 0 := by rw [← hτ_eq]; exact hτ_pos.ne'
    field_simp [hne]
    nlinarith
  · change Real.sqrt e₁ = (1 / τ) * (e₁ + δ * 1)
    rw [hδ_eq, hτ_eq]
    have hsq1 : Real.sqrt e₁ * Real.sqrt e₁ = e₁ := Real.mul_self_sqrt he₁.le
    have hne : Real.sqrt e₀ + Real.sqrt e₁ ≠ 0 := by rw [← hτ_eq]; exact hτ_pos.ne'
    field_simp [hne]
    nlinarith

/-- Closed-form squared root fidelity formula for `2 × 2` positive-definite matrices:
`F(C^2, D)^2 = Tr(C^2 D) + 2 √(det D) det C`. -/
lemma sq_rootFidelity_two {C D : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosDef) (hD : D.PosDef) :
    (rootFidelity (matRpow C 2) D) ^ 2 =
      realTrace (C ^ 2 * D) + 2 * Real.sqrt D.det.re * C.det.re := by
  let P := matRpow C 2
  have hP_eq : P = C ^ 2 := matRpow_two hC.posSemidef
  have hP : P.PosDef := matRpow_posDef hC 2
  let Dh := matRpow D (1 / 2)
  have hDh : Dh.PosDef := matRpow_posDef hD (1 / 2)
  let X := Dh * P * Dh
  have hX : X.PosDef := posDef_sandwich hDh.isHermitian hDh.isUnit hP
  unfold rootFidelity
  change (realTrace (matRpow X (1 / 2))) ^ 2 = _
  rw [sq_realTrace_matRpow_half_two hX]
  have h_trX : realTrace X = realTrace (C ^ 2 * D) := by
    unfold realTrace
    have h1 : (Dh * P * Dh).trace = (P * (Dh * Dh)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
    have h2 : Dh * Dh = D := by
      simp only [Dh, ← matRpow_add hD, (by ring : (1 / 2 : ℝ) + 1 / 2 = 1),
        matRpow_one hD.posSemidef]
    rw [h1, h2, hP_eq]
  obtain ⟨_, hC_det_eq, hC_det_pos⟩ := posDef_det_eq_ofReal_re_and_pos hC
  obtain ⟨_, hD_det_eq, hD_det_pos⟩ := posDef_det_eq_ofReal_re_and_pos hD
  have h_detX : X.det.re = D.det.re * (C.det.re ^ 2) := by
    have h1 : X.det = D.det * P.det := by
      calc
        (Dh * P * Dh).det = (Dh.det * Dh.det) * P.det := by
          simp only [Matrix.det_mul]; ring
        _ = (Dh * Dh).det * P.det := by rw [← Matrix.det_mul]
        _ = D.det * P.det := by
          simp only [Dh, ← matRpow_add hD, (by ring : (1 / 2 : ℝ) + 1 / 2 = 1),
            matRpow_one hD.posSemidef]
    have h2 : P.det = (C.det) ^ 2 := by
      rw [hP_eq, sq, sq, Matrix.det_mul]
    rw [h1, h2, hD_det_eq, hC_det_eq]
    norm_cast
  rw [h_trX, h_detX, Real.sqrt_mul hD_det_pos.le, Real.sqrt_sq hC_det_pos.le]
  ring

/-- Closed-form squared geometric mean trace formula for `2 × 2` positive-definite matrices:
with `P = C^2` and `r = √(det D) / det C`,
`(Tr(C^2 #_{1/2} D))^2 = (Tr D + r Tr(C^2))^2 / (Tr((C^2)⁻¹ D) + 2 r)`. -/
lemma sq_geomMeanTrace_two {C D : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosDef) (hD : D.PosDef) :
    let P := C ^ 2
    let r := Real.sqrt D.det.re / C.det.re
    (geomMeanTrace (matRpow C 2) D) ^ 2 =
      (realTrace D + r * realTrace P) ^ 2 / (realTrace (P⁻¹ * D) + 2 * r) := by
  intro P r
  have hP_rpow : matRpow C 2 = P := matRpow_two hC.posSemidef
  have hP : P.PosDef := hP_rpow ▸ matRpow_posDef hC 2
  let Ph := matRpow P (1 / 2)
  let Pnh := matRpow P (-(1 / 2))
  have hPh : Ph.PosDef := matRpow_posDef hP (1 / 2)
  have hPnh : Pnh.PosDef := matRpow_posDef hP (-(1 / 2))
  let X := Pnh * D * Pnh
  have hX : X.PosDef := posDef_sandwich hPnh.isHermitian hPnh.isUnit hD
  have h_trX : realTrace X = realTrace (P⁻¹ * D) := by
    unfold realTrace
    have h1 : (Pnh * D * Pnh).trace = ((Pnh * Pnh) * D).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have h2 : Pnh * Pnh = P⁻¹ := by
      simp only [Pnh, ← matRpow_add hP, (by ring : -(1 / 2 : ℝ) + -(1 / 2) = -1),
        matRpow_neg_one hP]
    rw [h1, h2]
  obtain ⟨_, hC_det_eq, hC_det_pos⟩ := posDef_det_eq_ofReal_re_and_pos hC
  obtain ⟨_, hD_det_eq, hD_det_pos⟩ := posDef_det_eq_ofReal_re_and_pos hD
  obtain ⟨_, hPinv_det_eq, _⟩ := posDef_det_eq_ofReal_re_and_pos hP.inv
  have h_sqrt_detX : Real.sqrt X.det.re = r := by
    have h1 : X.det = P⁻¹.det * D.det := by
      calc
        (Pnh * D * Pnh).det = (Pnh.det * Pnh.det) * D.det := by
          simp only [Matrix.det_mul]; ring
        _ = (Pnh * Pnh).det * D.det := by rw [← Matrix.det_mul]
        _ = P⁻¹.det * D.det := by
          simp only [Pnh, ← matRpow_add hP, (by ring : -(1 / 2 : ℝ) + -(1 / 2) = -1),
            matRpow_neg_one hP]
    have hP_det : P.det = ((C.det.re ^ 2 : ℝ) : ℂ) := by
      dsimp [P]
      conv_lhs => rw [sq, Matrix.det_mul, hC_det_eq]
      push_cast
      ring
    have h_inv_prod : (C.det.re ^ 2) * P⁻¹.det.re = 1 := by
      have hmul : P.det * P⁻¹.det = 1 := by
        rw [← Matrix.det_mul,
          Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
          Matrix.det_one]
      rw [hP_det, hPinv_det_eq, ← Complex.ofReal_mul] at hmul
      exact_mod_cast hmul
    have hPinv_re : P⁻¹.det.re = 1 / (C.det.re ^ 2) := by
      field_simp [hC_det_pos.ne']
      linarith
    have hX_re : X.det.re = D.det.re / (C.det.re ^ 2) := by
      conv_lhs => rw [h1, hPinv_det_eq, hD_det_eq, ← Complex.ofReal_mul, Complex.ofReal_re, hPinv_re]
      ring
    rw [hX_re, Real.sqrt_div hD_det_pos.le, Real.sqrt_sq hC_det_pos.le]
  let τ := Real.sqrt (realTrace (P⁻¹ * D) + 2 * r)
  have hτ_pos : 0 < τ := by
    have hX_tr_pos : 0 < realTrace X := posDef_realTrace_pos_two hX
    have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hD_det_pos) hC_det_pos
    dsimp [τ]
    rw [← h_trX]
    exact Real.sqrt_pos.mpr (by linarith)
  have h_opGM_eq : opGeomMean P D (1 / 2) = ((1 / τ : ℝ) : ℂ) • (D + (r : ℂ) • P) := by
    unfold opGeomMean
    change Ph * matRpow X (1 / 2) * Ph = _
    rw [matRpow_half_two_eq hX, h_sqrt_detX, h_trX]
    change Ph * (((1 / τ : ℝ) : ℂ) • (X + (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * Ph = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have hPhXPh : Ph * X * Ph = D := by
      calc
        Ph * (Pnh * D * Pnh) * Ph
            = (Ph * Pnh) * D * (Pnh * Ph) := by simp only [Matrix.mul_assoc]
        _ = D := by
            rw [matRpow_mul_neg_self hP (1 / 2), matRpow_neg_mul_self hP (1 / 2),
              Matrix.one_mul, Matrix.mul_one]
    have hPhPh : Ph * Ph = P := by
      simp only [Ph, ← matRpow_add hP, (by ring : (1 / 2 : ℝ) + 1 / 2 = 1),
        matRpow_one hP.posSemidef]
    rw [hPhXPh, hPhPh]
  unfold geomMeanTrace
  rw [hP_rpow, h_opGM_eq]
  have h_tr_lin : realTrace (((1 / τ : ℝ) : ℂ) • (D + (r : ℂ) • P)) =
      (1 / τ) * (realTrace D + r * realTrace P) := by
    unfold realTrace
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul]
    simp [smul_eq_mul]
  rw [h_tr_lin]
  have hτ_sq : τ ^ 2 = realTrace (P⁻¹ * D) + 2 * r := by
    dsimp [τ]
    refine Real.sq_sqrt ?_
    have h1 : 0 < realTrace X := posDef_realTrace_pos_two hX
    have h2 : 0 < r := div_pos (Real.sqrt_pos.mpr hD_det_pos) hC_det_pos
    linarith [h_trX]
  calc
    ((1 / τ) * (realTrace D + r * realTrace P)) ^ 2
        = (realTrace D + r * realTrace P) ^ 2 / (τ ^ 2) := by ring
    _ = (realTrace D + r * realTrace P) ^ 2 / (realTrace (P⁻¹ * D) + 2 * r) := by rw [hτ_sq]

/-- Sylvester criterion helper for `2 × 2` real symmetric matrices embedded in
`Matrix (Fin 2) (Fin 2) ℂ`. -/
private lemma posDef_two_of_real_symm {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)]).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)]
  have hM_herm : M.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun x hx => ?_⟩
  have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    rw [not_or, not_ne_iff, not_ne_iff] at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have h_im : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
    simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      RCLike.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_im, Complex.mul_im,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h_re_eq : (star x ⬝ᵥ (M *ᵥ x)).re =
      ((a * (x 0).re + b * (x 1).re) ^ 2 + (a * (x 0).im + b * (x 1).im) ^ 2 +
        (a * c - b ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2)) / a := by
    simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
      RCLike.star_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re,
      Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    field_simp [ha.ne']
    ring
  have h_re_pos : 0 < (star x ⬝ᵥ (M *ᵥ x)).re := by
    rw [h_re_eq]
    refine div_pos ?_ ha
    by_cases hx1 : x 1 = 0
    · rcases hx_ne with hx0 | hx1_ne
      · have h0_sq : 0 < (x 0).re ^ 2 + (x 0).im ^ 2 := by
          by_contra hle
          have hre : (x 0).re = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
          have him : (x 0).im = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
          exact hx0 (Complex.ext hre him)
        rw [hx1, Complex.zero_re, Complex.zero_im]
        have ha2 : 0 < a ^ 2 * ((x 0).re ^ 2 + (x 0).im ^ 2) := mul_pos (sq_pos_of_pos ha) h0_sq
        nlinarith
      · exact absurd hx1 hx1_ne
    · have h1_sq : 0 < (x 1).re ^ 2 + (x 1).im ^ 2 := by
        by_contra hle
        have hre : (x 1).re = 0 := by nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
        have him : (x 1).im = 0 := by nlinarith [sq_nonneg (x 1).re, sq_nonneg (x 1).im]
        exact hx1 (Complex.ext hre him)
      have h3 : 0 < (a * c - b ^ 2) * ((x 1).re ^ 2 + (x 1).im ^ 2) := mul_pos hdet h1_sq
      nlinarith [sq_nonneg (a * (x 0).re + b * (x 1).re),
        sq_nonneg (a * (x 0).im + b * (x 1).im)]
  exact RCLike.pos_iff.mpr ⟨h_re_pos, h_im⟩

/-- Explicit `2 × 2` inverse formula for real symmetric matrices in `Matrix (Fin 2) (Fin 2) ℂ`. -/
private lemma inv_two_real_symm {a b c : ℝ} (hdet : a * c - b ^ 2 ≠ 0) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)])⁻¹ =
      !![((c / (a * c - b ^ 2) : ℝ) : ℂ), ((-b / (a * c - b ^ 2) : ℝ) : ℂ);
         ((-b / (a * c - b ^ 2) : ℝ) : ℂ), ((a / (a * c - b ^ 2) : ℝ) : ℂ)] := by
  have hmul : (!![(a : ℂ), (b : ℂ); (b : ℂ), (c : ℂ)]) *
      (!![((c / (a * c - b ^ 2) : ℝ) : ℂ), ((-b / (a * c - b ^ 2) : ℝ) : ℂ);
          ((-b / (a * c - b ^ 2) : ℝ) : ℂ), ((a / (a * c - b ^ 2) : ℝ) : ℂ)]) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      norm_cast
      field_simp [hdet]
      ring
  exact Matrix.inv_eq_right_inv hmul

/-- Shared strictly positive rational `2 × 2` matrix
`D = (1 / 5) ![![4, 2], ![2, 1]] + (1 / (1024^2 - 1)) I_2`
with rational determinant square root `√(det D) = 1024 / (1024^2 - 1)`. -/
def sharedQubitD : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 5 : ℝ) : ℂ) • !![(4 : ℂ), 2; 2, 1] +
    ((1 / (1024 ^ 2 - 1 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

lemma sharedQubitD_eq_entries :
    sharedQubitD =
      !![((838861 / 1048575 : ℝ) : ℂ), ((2 / 5 : ℝ) : ℂ);
         ((2 / 5 : ℝ) : ℂ), ((209716 / 1048575 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sharedQubitD] <;> norm_num

lemma sharedQubitD_posDef : sharedQubitD.PosDef := by
  rw [sharedQubitD_eq_entries]
  exact posDef_two_of_real_symm (by norm_num) (by norm_num)

lemma sqrt_det_sharedQubitD :
    Real.sqrt sharedQubitD.det.re = 1024 / (1024 ^ 2 - 1) := by
  have h_det : sharedQubitD.det.re = (1024 / (1024 ^ 2 - 1 : ℝ)) ^ 2 := by
    rw [sharedQubitD_eq_entries, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  rw [h_det, Real.sqrt_sq (by norm_num)]

/-- Positive-end base matrix `C = diag(1, 4)` for the root fidelity counterexample. -/
def posEndC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), (4 : ℂ)]

/-- Positive-end rank-one perturbation vector `w = (1, -1)ᵀ`. -/
def posEndW : Fin 2 → ℂ :=
  ![(1 : ℂ), (-1 : ℂ)]

/-- Positive-end rank-one incremented matrix `C' = C + w wᴴ`. -/
def posEndC' : Matrix (Fin 2) (Fin 2) ℂ :=
  posEndC + pureProj posEndW

/-- **Explicit Rational `2 × 2` Rank-One Counterexample for Positive-End Root Fidelity**:
At `s = q = 1 / 2`, `x = 2`, `y = 1`, `C = diag(1, 4) ≻ 0`, `w = (1, -1)ᵀ`, and
`C' = C + w wᴴ ≥ C`, we have `0 ≺ C ≤ C'`, `D ≻ 0`, and
`F(C'^2, D)^2 - F(C^2, D)^2 = -136392 / 349525 < 0`,
hence `F(C'^2, D) < F(C^2, D)`. -/
theorem positive_end_rootFidelity_counterexample :
    posEndC.PosDef ∧
    posEndC'.PosDef ∧
    posEndC ≤ posEndC' ∧
    (rootFidelity (matRpow posEndC' 2) sharedQubitD) ^ 2 -
      (rootFidelity (matRpow posEndC 2) sharedQubitD) ^ 2 = -136392 / 349525 ∧
    rootFidelity (matRpow posEndC' 2) sharedQubitD <
      rootFidelity (matRpow posEndC 2) sharedQubitD := by
  have hC_eq : posEndC = !![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((4 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [posEndC]
  have hC'_eq : posEndC' = !![((2 : ℝ) : ℂ), ((-1 : ℝ) : ℂ); ((-1 : ℝ) : ℂ), ((5 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [posEndC', posEndC, posEndW, pureProj_apply] <;> norm_num
  have hC_pos : posEndC.PosDef := by
    rw [hC_eq]; exact posDef_two_of_real_symm (by norm_num) (by norm_num)
  have hC'_pos : posEndC'.PosDef := by
    rw [hC'_eq]; exact posDef_two_of_real_symm (by norm_num) (by norm_num)
  have hCC' : posEndC ≤ posEndC' := by
    rw [Matrix.le_iff]
    have hsub : posEndC' - posEndC = pureProj posEndW := add_sub_cancel_left _ _
    rw [hsub]
    exact pureProj_posSemidef posEndW
  have h_sq_diff :
      (rootFidelity (matRpow posEndC' 2) sharedQubitD) ^ 2 -
        (rootFidelity (matRpow posEndC 2) sharedQubitD) ^ 2 = -136392 / 349525 := by
    rw [sq_rootFidelity_two hC'_pos sharedQubitD_posDef,
      sq_rootFidelity_two hC_pos sharedQubitD_posDef, sqrt_det_sharedQubitD]
    rw [hC_eq, hC'_eq, sharedQubitD_eq_entries]
    simp only [sq, realTrace, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hF'_pos : 0 < rootFidelity (matRpow posEndC' 2) sharedQubitD := by
    unfold rootFidelity
    have hDh : (matRpow sharedQubitD (1 / 2)).PosDef := matRpow_posDef sharedQubitD_posDef (1 / 2)
    exact posDef_realTrace_pos_two
      (matRpow_posDef (posDef_sandwich hDh.isHermitian hDh.isUnit (matRpow_posDef hC'_pos 2))
        (1 / 2))
  have hF_pos : 0 < rootFidelity (matRpow posEndC 2) sharedQubitD := by
    unfold rootFidelity
    have hDh : (matRpow sharedQubitD (1 / 2)).PosDef := matRpow_posDef sharedQubitD_posDef (1 / 2)
    exact posDef_realTrace_pos_two
      (matRpow_posDef (posDef_sandwich hDh.isHermitian hDh.isUnit (matRpow_posDef hC_pos 2))
        (1 / 2))
  have hF_lt : rootFidelity (matRpow posEndC' 2) sharedQubitD <
      rootFidelity (matRpow posEndC 2) sharedQubitD := by
    nlinarith [h_sq_diff, hF'_pos, hF_pos]
  exact ⟨hC_pos, hC'_pos, hCC', h_sq_diff, hF_lt⟩

/-- Negative-end base matrix `C = diag(1, 1 / 4)` for the operator geometric mean counterexample. -/
def negEndC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1 : ℂ), ((1 / 4 : ℝ) : ℂ)]

/-- Negative-end rank-one perturbation vector `w = (1, -1 / 4)ᵀ`. -/
def negEndW : Fin 2 → ℂ :=
  ![(1 : ℂ), ((-1 / 4 : ℝ) : ℂ)]

/-- Negative-end rank-one incremented matrix `C' = C + w wᴴ`. -/
def negEndC' : Matrix (Fin 2) (Fin 2) ℂ :=
  negEndC + pureProj negEndW

/-- **Explicit Rational `2 × 2` Rank-One Counterexample for Negative-End Operator Geometric Mean**:
At `s = q = 1 / 2`, `x = 2`, `y = 1`, `C = diag(1, 1 / 4) ≻ 0`, `w = (1, -1 / 4)ᵀ`, and
`C' = C + w wᴴ ≥ C`, we have `0 ≺ C ≤ C'`, `D ≻ 0`, and
`(Tr(C'^2 #_{1/2} D))^2 - (Tr(C^2 #_{1/2} D))^2 = -12705629790533766264 / 553686436222464843925 < 0`,
hence `Tr(C'^2 #_{1/2} D) < Tr(C^2 #_{1/2} D)`. -/
theorem negative_end_geomMeanTrace_counterexample :
    negEndC.PosDef ∧
    negEndC'.PosDef ∧
    negEndC ≤ negEndC' ∧
    (geomMeanTrace (matRpow negEndC' 2) sharedQubitD) ^ 2 -
      (geomMeanTrace (matRpow negEndC 2) sharedQubitD) ^ 2 =
        -12705629790533766264 / 553686436222464843925 ∧
    geomMeanTrace (matRpow negEndC' 2) sharedQubitD <
      geomMeanTrace (matRpow negEndC 2) sharedQubitD := by
  have hC_eq :
      negEndC = !![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((1 / 4 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [negEndC]
  have hC'_eq :
      negEndC' =
        !![((2 : ℝ) : ℂ), ((-1 / 4 : ℝ) : ℂ); ((-1 / 4 : ℝ) : ℂ), ((5 / 16 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [negEndC', negEndC, negEndW, pureProj_apply] <;> norm_num
  have hC_pos : negEndC.PosDef := by
    rw [hC_eq]; exact posDef_two_of_real_symm (by norm_num) (by norm_num)
  have hC'_pos : negEndC'.PosDef := by
    rw [hC'_eq]; exact posDef_two_of_real_symm (by norm_num) (by norm_num)
  have hCC' : negEndC ≤ negEndC' := by
    rw [Matrix.le_iff]
    have hsub : negEndC' - negEndC = pureProj negEndW := add_sub_cancel_left _ _
    rw [hsub]
    exact pureProj_posSemidef negEndW
  have hP_eq :
      negEndC ^ 2 = !![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((1 / 16 : ℝ) : ℂ)] := by
    rw [hC_eq, sq]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  have hP'_eq :
      negEndC' ^ 2 =
        !![((65 / 16 : ℝ) : ℂ), ((-37 / 64 : ℝ) : ℂ);
           ((-37 / 64 : ℝ) : ℂ), ((41 / 256 : ℝ) : ℂ)] := by
    rw [hC'_eq, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hP_inv_eq :
      (negEndC ^ 2)⁻¹ = !![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ); ((0 : ℝ) : ℂ), ((16 : ℝ) : ℂ)] := by
    rw [hP_eq, inv_two_real_symm (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      norm_num
  have hP'_inv_eq :
      (negEndC' ^ 2)⁻¹ =
        !![((41 / 81 : ℝ) : ℂ), ((148 / 81 : ℝ) : ℂ);
           ((148 / 81 : ℝ) : ℂ), ((1040 / 81 : ℝ) : ℂ)] := by
    rw [hP'_eq, inv_two_real_symm (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      norm_num
  have h_sq_diff :
      (geomMeanTrace (matRpow negEndC' 2) sharedQubitD) ^ 2 -
        (geomMeanTrace (matRpow negEndC 2) sharedQubitD) ^ 2 =
          -12705629790533766264 / 553686436222464843925 := by
    rw [sq_geomMeanTrace_two hC'_pos sharedQubitD_posDef,
      sq_geomMeanTrace_two hC_pos sharedQubitD_posDef,
      sqrt_det_sharedQubitD, hP_inv_eq, hP'_inv_eq, hP_eq, hP'_eq, hC_eq, hC'_eq,
      sharedQubitD_eq_entries]
    simp only [realTrace, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hG'_pos : 0 < geomMeanTrace (matRpow negEndC' 2) sharedQubitD :=
    posDef_realTrace_pos_two
      (opGeomMean_posDef (matRpow_posDef hC'_pos 2) sharedQubitD_posDef (1 / 2))
  have hG_pos : 0 < geomMeanTrace (matRpow negEndC 2) sharedQubitD :=
    posDef_realTrace_pos_two
      (opGeomMean_posDef (matRpow_posDef hC_pos 2) sharedQubitD_posDef (1 / 2))
  have hG_lt : geomMeanTrace (matRpow negEndC' 2) sharedQubitD <
      geomMeanTrace (matRpow negEndC 2) sharedQubitD := by
    nlinarith [h_sq_diff, hG'_pos, hG_pos]
  exact ⟨hC_pos, hC'_pos, hCC', h_sq_diff, hG_lt⟩

end PureBoundaryPower
