module

public import QuantumUnified.CoherenceJump.IsoFidelitySource

/-!
# Unique Interior Critical Parameter & Rational 2D Separation (`Q11 Main VII §2`)

Formalizes the 2D full-rank rational target `P = (1/65) diag(64, 1)`,
`Q = (1/325) [[68, 126], [126, 257]]` on the `QuantumUnified/Basic.lean` matrix foundation:
1. Unitary involution `U = (1/√5) [[1, 2], [2, -1]]` satisfies `Uᴴ = U`, `U * U = 1`,
   `U * P * Uᴴ = Q`, while `P` and `Q` strictly fail to commute;
2. Explicit positive definite matrix fractional powers `P^{1/2}, Q^{1/2}, P^{1/3}, P^{2/3}, Q^{1/3}`,
   `M_{1/2}^{1/2} = (Q^{1/2} P Q^{1/2})^{1/2}`, and `M_{3/4}^{3/4} = (Q^{1/3} P^{2/3} Q^{1/3})^{3/4}`
   are constructed as actual `2 × 2` matrices on `Matrix (Fin 2) (Fin 2) ℂ` and verified via
   exact matrix power identities (`R^2 = A`, `R^3 = A`, `R^4 = A^3`);
3. Exact matrix traces yield `K(1/2, 1) = 129/325`, `K(1/2, 1/2)² = 5249/21125`, and
   `0 < K(1/2, 3/4) < 43/100`. Via `(43/100)^12 < (5249/21125)^7` and `(43/100)^8 < (129/325)^7`,
   the interior exponent `J(1/2, 3/4)` strictly dominates BOTH the sandwiched boundary `z = 1/2`
   and the Chernoff boundary `z = 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumUnified.CoherenceJump

open Matrix BigOperators QuantumUnified
open scoped ComplexConjugate

/-! ## 1. The Explicit 2D Rational Target `(P, Q)` and Unitary Involution `U` -/

/-- Target state `P = (1/65) diag(64, 1)`. -/
def targetP : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(64 / 65 : ℂ), 0; 0, (1 / 65 : ℂ)]

/-- Target state `Q = (1/325) [[68, 126], [126, 257]]`. -/
def targetQ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(68 / 325 : ℂ), (126 / 325 : ℂ); (126 / 325 : ℂ), (257 / 325 : ℂ)]

/-- Bundled 2-hypothesis 2D rational target experiment `(P, Q)`. -/
def rationalTargetExp : Experiment 2 2 :=
  ![targetP, targetQ]

/-- Unitary involution `U = (1/√5) [[1, 2], [2, -1]]` exchanging `P` and `Q`. -/
def swapUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / Real.sqrt 5 : ℝ) : ℂ)) • !![(1 : ℂ), 2; 2, -1]

theorem swapUnitary_hermitian : swapUnitary.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapUnitary, conjTranspose_apply]

private lemma inv_sqrt5_sq :
    ((1 / Real.sqrt 5 : ℝ) : ℂ) * ((1 / Real.sqrt 5 : ℝ) : ℂ) = ((1 / 5 : ℝ) : ℂ) := by
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hr : (1 / Real.sqrt 5 : ℝ) * (1 / Real.sqrt 5 : ℝ) = (1 / 5 : ℝ) := by
    calc
      (1 / Real.sqrt 5) * (1 / Real.sqrt 5) = 1 / (Real.sqrt 5 * Real.sqrt 5) := by ring
      _ = 1 / 5 := by rw [hsq]
  exact_mod_cast hr

theorem swapUnitary_mul_self : swapUnitary * swapUnitary = 1 := by
  unfold swapUnitary
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt5_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact unitary conjugation `U * P * Uᴴ = Q`. -/
theorem swapUnitary_conj_targetP :
    swapUnitary * targetP * swapUnitaryᴴ = targetQ := by
  rw [swapUnitary_hermitian.eq]
  unfold swapUnitary
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [inv_sqrt5_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [targetP, targetQ, Matrix.mul_apply, Fin.sum_univ_two]

theorem targetP_isPD : IsPD targetP := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [targetP, conjTranspose_apply]
  · have hP_eq : targetP = !![((64 / 65 : ℝ) : ℂ), ((0 : ℝ) : ℂ);
                               ((0 : ℝ) : ℂ), ((1 / 65 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [targetP]
    rw [hP_eq]
    exact pos_quad_of_det_pos (by norm_num) (by norm_num) v hv

theorem targetQ_isPD : IsPD targetQ := by
  refine ⟨?_, fun v hv => ?_⟩
  · rw [← swapUnitary_conj_targetP]
    exact (targetP_isPD.isPSD.conj swapUnitary).1
  · rw [← swapUnitary_conj_targetP, vecQuad_conj]
    apply targetP_isPD.2 (swapUnitaryᴴ *ᵥ v)
    intro hzero
    apply hv
    have hmul : swapUnitary *ᵥ (swapUnitaryᴴ *ᵥ v) = 0 := by rw [hzero, mulVec_zero]
    rw [swapUnitary_hermitian.eq, mulVec_mulVec, swapUnitary_mul_self, one_mulVec] at hmul
    exact hmul

/-- Both `P` and `Q` are faithful (strictly positive definite, unit-trace) quantum states. -/
theorem rationalTarget_isFaithful : IsFaithfulExperiment rationalTargetExp := by
  intro i
  fin_cases i
  · change IsFaithfulState targetP
    refine ⟨targetP_isPD, ?_⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, targetP,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · change IsFaithfulState targetQ
    refine ⟨targetQ_isPD, ?_⟩
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, targetQ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- `P` and `Q` strictly do not commute. -/
theorem rationalTarget_noncommuting : targetP * targetQ ≠ targetQ * targetP := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [targetP, targetQ, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-! ## 2. Exact `2 × 2` Matrix Fractional Powers at `z = 1`, `z = 1/2`, and `z = 3/4` -/

/-- Exact matrix square root `P^{1/2} = (1/√65) diag(8, 1)`. -/
def targetP_half : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / Real.sqrt 65 : ℝ) : ℂ)) • !![(8 : ℂ), 0; 0, 1]

/-- Exact matrix square root `Q^{1/2} = (1 / (5 √65)) [[12, 14], [14, 33]]`. -/
def targetQ_half : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / (5 * Real.sqrt 65) : ℝ) : ℂ)) • !![(12 : ℂ), 14; 14, 33]

theorem targetP_half_sq : IsPD targetP_half ∧ targetP_half * targetP_half = targetP := by
  have hs_pos : 0 < Real.sqrt 65 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 65 * Real.sqrt 65 = 65 := Real.mul_self_sqrt (by norm_num)
  have hsc_r : (1 / Real.sqrt 65 : ℝ) * (1 / Real.sqrt 65 : ℝ) = (1 / 65 : ℝ) := by
    calc
      (1 / Real.sqrt 65) * (1 / Real.sqrt 65) = 1 / (Real.sqrt 65 * Real.sqrt 65) := by ring
      _ = 1 / 65 := by rw [hsq]
  have hsc : ((1 / Real.sqrt 65 : ℝ) : ℂ) * ((1 / Real.sqrt 65 : ℝ) : ℂ) = ((1 / 65 : ℝ) : ℂ) := by
    exact_mod_cast hsc_r
  refine ⟨⟨?_, fun v hv => ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [targetP_half, conjTranspose_apply]
  · unfold targetP_half
    rw [vecQuad_smul_real]
    apply mul_pos (div_pos one_pos hs_pos)
    have h8 : !![(8 : ℂ), 0; 0, 1] = !![((8 : ℝ) : ℂ), ((0 : ℝ) : ℂ);
                                        ((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [h8]
    exact pos_quad_of_det_pos (by norm_num) (by norm_num) v hv
  · unfold targetP_half
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [targetP, Matrix.mul_apply, Fin.sum_univ_two]

theorem targetQ_half_eq_conj :
    targetQ_half = swapUnitary * targetP_half * swapUnitaryᴴ := by
  rw [swapUnitary_hermitian.eq]
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hsc_r : (1 / Real.sqrt 5 : ℝ) *
      ((1 / Real.sqrt 65 : ℝ) * (1 / Real.sqrt 5 : ℝ)) =
      (1 / (5 * Real.sqrt 65) : ℝ) := by
    calc
      (1 / Real.sqrt 5) * ((1 / Real.sqrt 65) * (1 / Real.sqrt 5))
          = 1 / ((Real.sqrt 5 * Real.sqrt 5) * Real.sqrt 65) := by ring
      _ = 1 / (5 * Real.sqrt 65) := by rw [hsq5]
  have hsc : ((1 / Real.sqrt 5 : ℝ) : ℂ) *
      (((1 / Real.sqrt 65 : ℝ) : ℂ) * ((1 / Real.sqrt 5 : ℝ) : ℂ)) =
      ((1 / (5 * Real.sqrt 65) : ℝ) : ℂ) := by
    exact_mod_cast hsc_r
  unfold swapUnitary targetP_half targetQ_half
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hsc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem targetQ_half_sq : IsPD targetQ_half ∧ targetQ_half * targetQ_half = targetQ := by
  refine ⟨⟨?_, fun v hv => ?_⟩, ?_⟩
  · rw [targetQ_half_eq_conj]
    exact (targetP_half_sq.1.isPSD.conj swapUnitary).1
  · rw [targetQ_half_eq_conj, vecQuad_conj]
    apply targetP_half_sq.1.2 (swapUnitaryᴴ *ᵥ v)
    intro hz; apply hv
    have hm : swapUnitary *ᵥ (swapUnitaryᴴ *ᵥ v) = 0 := by rw [hz, mulVec_zero]
    rw [swapUnitary_hermitian.eq, mulVec_mulVec, swapUnitary_mul_self, one_mulVec] at hm
    exact hm
  · rw [targetQ_half_eq_conj, swapUnitary_hermitian.eq]
    calc
      (swapUnitary * targetP_half * swapUnitary) * (swapUnitary * targetP_half * swapUnitary)
          = swapUnitary * (targetP_half * (swapUnitary * swapUnitary) * targetP_half) *
            swapUnitary := by simp [Matrix.mul_assoc]
      _ = swapUnitary * (targetP_half * targetP_half) * swapUnitary := by
        rw [swapUnitary_mul_self, Matrix.mul_one]
      _ = swapUnitary * targetP * swapUnitaryᴴ := by
        rw [targetP_half_sq.2, swapUnitary_hermitian.eq]
      _ = targetQ := swapUnitary_conj_targetP

/-- Exact Chernoff midpoint trace `K(1/2, 1) = Re Tr(P^{1/2} Q^{1/2}) = 129 / 325`. -/
def K_chernoff : ℝ := (Matrix.trace (targetP_half * targetQ_half)).re

theorem K_chernoff_eq : K_chernoff = 129 / 325 := by
  have hsq : Real.sqrt 65 * Real.sqrt 65 = 65 := Real.mul_self_sqrt (by norm_num)
  have hsc_r : (1 / Real.sqrt 65 : ℝ) * (1 / (5 * Real.sqrt 65) : ℝ) = (1 / 325 : ℝ) := by
    calc
      (1 / Real.sqrt 65) * (1 / (5 * Real.sqrt 65))
          = 1 / (5 * (Real.sqrt 65 * Real.sqrt 65)) := by ring
      _ = 1 / 325 := by rw [hsq]; norm_num
  have hsc : ((1 / Real.sqrt 65 : ℝ) : ℂ) * ((1 / (5 * Real.sqrt 65) : ℝ) : ℂ) =
      ((1 / 325 : ℝ) : ℂ) := by
    exact_mod_cast hsc_r
  unfold K_chernoff targetP_half targetQ_half
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc]
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  norm_num

/-! ### Sandwiched Boundary `z = 1/2`: Exact Matrix Square Root of `Q^{1/2} P Q^{1/2}` -/

/-- Sandwiched inner matrix `S_{1/2} = Q^{1/2} * P * Q^{1/2}`. -/
def sandwichInnerHalf : Matrix (Fin 2) (Fin 2) ℂ :=
  targetQ_half * targetP * targetQ_half

/-- Explicit positive definite square root `R_{1/2} = (S_{1/2} + (64/4225) I) / √(5249/21125)`
    satisfying `R_{1/2}^2 = Q^{1/2} P Q^{1/2}`. -/
def sandwichRootHalf : Matrix (Fin 2) (Fin 2) ℂ :=
  let s := Real.sqrt (5249 / 21125)
  (((1 / s : ℝ) : ℂ)) •
    (sandwichInnerHalf + ((64 / 4225 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Exact sandwiched boundary value `K(1/2, 1/2) = Re Tr((Q^{1/2} P Q^{1/2})^{1/2})`. -/
def K_sandwich : ℝ := (Matrix.trace sandwichRootHalf).re

theorem sandwichRootHalf_isPSDSqrt_and_val :
    IsPSDSqrt sandwichInnerHalf sandwichRootHalf ∧
    0 < K_sandwich ∧ K_sandwich ^ 2 = 5249 / 21125 := by
  have hsq65 : Real.sqrt 65 * Real.sqrt 65 = 65 := Real.mul_self_sqrt (by norm_num)
  have hsc_r : (1 / (5 * Real.sqrt 65) : ℝ) * (1 / (5 * Real.sqrt 65) : ℝ) =
      (1 / 1625 : ℝ) := by
    calc
      (1 / (5 * Real.sqrt 65)) * (1 / (5 * Real.sqrt 65))
          = 1 / (25 * (Real.sqrt 65 * Real.sqrt 65)) := by ring
      _ = 1 / 1625 := by rw [hsq65]; norm_num
  have hsc : ((1 / (5 * Real.sqrt 65) : ℝ) : ℂ) * ((1 / (5 * Real.sqrt 65) : ℝ) : ℂ) =
      ((1 / 1625 : ℝ) : ℂ) := by
    exact_mod_cast hsc_r
  have hS_explicit : sandwichInnerHalf =
      ((1 / 105625 : ℂ)) • !![(9412 : ℂ), 11214; 11214, 13633] := by
    unfold sandwichInnerHalf targetQ_half
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hsc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [targetP, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_psd : IsPSD sandwichInnerHalf := by
    unfold sandwichInnerHalf
    have hc := targetP_isPD.isPSD.conj targetQ_half
    rwa [targetQ_half_sq.1.1.eq] at hc
  set s := Real.sqrt (5249 / 21125)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s * s = 5249 / 21125 := Real.mul_self_sqrt (by norm_num)
  have hR_psd : IsPSD sandwichRootHalf :=
    (hS_psd.add ((isPSD_one 2).smul_real (by norm_num))).smul_real
      (div_nonneg zero_le_one (le_of_lt hs_pos))
  have hR_sq : sandwichRootHalf * sandwichRootHalf = sandwichInnerHalf := by
    change (((1 / s : ℝ) : ℂ) • (sandwichInnerHalf + ((64 / 4225 : ℝ) : ℂ) • 1)) *
        (((1 / s : ℝ) : ℂ) • (sandwichInnerHalf + ((64 / 4225 : ℝ) : ℂ) • 1)) =
        sandwichInnerHalf
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hCH : (sandwichInnerHalf + ((64 / 4225 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (sandwichInnerHalf + ((64 / 4225 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((5249 / 21125 : ℝ) : ℂ) • sandwichInnerHalf := by
      rw [hS_explicit]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hCH, smul_smul]
    have h1_r : (1 / s : ℝ) * (1 / s : ℝ) * (5249 / 21125 : ℝ) = 1 := by
      rw [← hs_sq]
      field_simp [ne_of_gt hs_pos]
    have h1 : (((1 / s : ℝ) : ℂ) * ((1 / s : ℝ) : ℂ)) * ((5249 / 21125 : ℝ) : ℂ) = 1 := by
      exact_mod_cast h1_r
    rw [h1, one_smul]
  have hK_eq : K_sandwich = s := by
    unfold K_sandwich sandwichRootHalf
    rw [hS_explicit, trace_smul, trace_add, trace_smul, trace_smul]
    have htr1 : Matrix.trace !![(9412 : ℂ), 11214; 11214, 13633] = (23045 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have htrI : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.one_apply]
      norm_num
    rw [htr1, htrI]
    have hsum_c : (1 / 105625 : ℂ) • (23045 : ℂ) + ((64 / 4225 : ℝ) : ℂ) • (2 : ℂ) =
        ((5249 / 21125 : ℝ) : ℂ) := by
      simp only [smul_eq_mul]
      norm_num
    rw [hsum_c]
    simp only [smul_eq_mul]
    have hnum : (1 / s : ℝ) * (5249 / 21125 : ℝ) = s := by
      rw [← hs_sq]
      field_simp [ne_of_gt hs_pos]
    have hc : (((1 / s : ℝ) : ℂ) * ((5249 / 21125 : ℝ) : ℂ)).re = s := by
      have hcast : ((1 / s : ℝ) : ℂ) * ((5249 / 21125 : ℝ) : ℂ) = (s : ℂ) := by
        exact_mod_cast hnum
      rw [hcast, Complex.ofReal_re]
    exact hc
  rw [hK_eq]
  exact ⟨⟨hR_psd, hR_sq⟩, hs_pos, by rw [pow_two]; exact hs_sq⟩

/-! ### Interior Point `z = 3/4`: Exact Matrix Cube & Three-Quarter Roots -/

/-- Exact cube-root scaling factor `c65 = ∛65`, constructed via `exp(log 65 / 3)` so `c65^3 = 65`. -/
def cbrt65 : ℝ := Real.exp (Real.log 65 / 3)

lemma cbrt65_pos : 0 < cbrt65 := Real.exp_pos _

lemma cbrt65_pow_three : cbrt65 ^ 3 = 65 := by
  unfold cbrt65
  rw [← Real.exp_nat_mul]
  have h3 : (3 : ℕ) * (Real.log 65 / 3) = Real.log 65 := by push_cast; ring
  rw [h3, Real.exp_log (by norm_num)]

/-- Exact matrix cube root `P^{1/3} = (1 / ∛65) diag(4, 1)`. -/
def targetP_cbrt : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / cbrt65 : ℝ) : ℂ)) • !![(4 : ℂ), 0; 0, 1]

/-- Exact matrix cube root `Q^{1/3} = (1 / (5 ∛65)) [[8, 6], [6, 17]]`. -/
def targetQ_cbrt : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / (5 * cbrt65) : ℝ) : ℂ)) • !![(8 : ℂ), 6; 6, 17]

theorem targetP_cbrt_cube :
    targetP_cbrt.IsHermitian ∧ targetP_cbrt * targetP_cbrt * targetP_cbrt = targetP := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [targetP_cbrt, conjTranspose_apply]
  · unfold targetP_cbrt
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsc_r : (1 / cbrt65 : ℝ) * ((1 / cbrt65 : ℝ) * (1 / cbrt65 : ℝ)) = (1 / 65 : ℝ) := by
      calc
        (1 / cbrt65) * ((1 / cbrt65) * (1 / cbrt65)) = 1 / (cbrt65 ^ 3) := by ring
        _ = 1 / 65 := by rw [cbrt65_pow_three]
    have hsc : ((1 / cbrt65 : ℝ) : ℂ) * (((1 / cbrt65 : ℝ) : ℂ) * ((1 / cbrt65 : ℝ) : ℂ)) =
        ((1 / 65 : ℝ) : ℂ) := by
      exact_mod_cast hsc_r
    rw [hsc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [targetP, Matrix.mul_apply, Fin.sum_univ_two]

theorem targetQ_cbrt_cube :
    targetQ_cbrt.IsHermitian ∧ targetQ_cbrt * targetQ_cbrt * targetQ_cbrt = targetQ := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [targetQ_cbrt, conjTranspose_apply]
  · unfold targetQ_cbrt
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsc_r : (1 / (5 * cbrt65) : ℝ) *
        ((1 / (5 * cbrt65) : ℝ) * (1 / (5 * cbrt65) : ℝ)) = (1 / 8125 : ℝ) := by
      calc
        (1 / (5 * cbrt65)) * ((1 / (5 * cbrt65)) * (1 / (5 * cbrt65)))
            = 1 / (125 * cbrt65 ^ 3) := by ring
        _ = 1 / 8125 := by rw [cbrt65_pow_three]; norm_num
    have hsc : ((1 / (5 * cbrt65) : ℝ) : ℂ) *
        (((1 / (5 * cbrt65) : ℝ) : ℂ) * ((1 / (5 * cbrt65) : ℝ) : ℂ)) =
        ((1 / 8125 : ℝ) : ℂ) := by
      exact_mod_cast hsc_r
    rw [hsc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [targetQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Interior sandwiched matrix `S_{3/4} = Q^{1/3} * P^{2/3} * Q^{1/3}`. -/
def sandwichInner34 : Matrix (Fin 2) (Fin 2) ℂ :=
  targetQ_cbrt * (targetP_cbrt * targetP_cbrt) * targetQ_cbrt

/-- Integer-scaled core matrix `A_{3/4} = 65^{4/3} S_{3/4} = (1/25) [[1060, 870], [870, 865]]`
    with exact trace `77` and determinant `256 = 16² = 4⁴`. -/
def coreMat34 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 25 : ℂ)) • !![(1060 : ℂ), 870; 870, 865]

lemma sandwichInner34_eq_core :
    sandwichInner34 = (((1 / cbrt65 ^ 4 : ℝ) : ℂ)) • coreMat34 := by
  unfold sandwichInner34 targetQ_cbrt targetP_cbrt coreMat34
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsc_r : (1 / (5 * cbrt65) : ℝ) *
      (((1 / cbrt65 : ℝ) * (1 / cbrt65 : ℝ)) * (1 / (5 * cbrt65) : ℝ)) =
      (1 / cbrt65 ^ 4 : ℝ) * (1 / 25 : ℝ) := by
    ring
  have hsc : ((1 / (5 * cbrt65) : ℝ) : ℂ) *
      ((((1 / cbrt65 : ℝ) : ℂ) * ((1 / cbrt65 : ℝ) : ℂ)) * ((1 / (5 * cbrt65) : ℝ) : ℂ)) =
      (((1 / cbrt65 ^ 4 : ℝ) : ℂ)) * (1 / 25 : ℂ) := by
    have hc : ((1 / (5 * cbrt65) : ℝ) : ℂ) *
        ((((1 / cbrt65 : ℝ) : ℂ) * ((1 / cbrt65 : ℝ) : ℂ)) * ((1 / (5 * cbrt65) : ℝ) : ℂ)) =
        (((1 / cbrt65 ^ 4 : ℝ) * (1 / 25 : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hsc_r
    rw [hc]
    norm_num
  rw [hsc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit matrix `1/2`-power and `1/4`-power of `coreMat34`:
    `B = (A_{3/4} + 16 I) / √109`, `C = (B + 4 I) / √(√109 + 8)`. -/
def coreMat34_half : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / Real.sqrt 109 : ℝ) : ℂ)) • (coreMat34 + (16 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

def coreMat34_quarter : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / Real.sqrt (Real.sqrt 109 + 8) : ℝ) : ℂ)) •
    (coreMat34_half + (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Explicit positive definite three-quarter power matrix `R_{3/4} = (S_{3/4})^{3/4}`! -/
def sandwichPower34 : Matrix (Fin 2) (Fin 2) ℂ :=
  (((1 / 65 : ℝ) : ℂ)) • (coreMat34_quarter * coreMat34_quarter * coreMat34_quarter)

/-- Exact interior reading `K(1/2, 3/4) = Re Tr((Q^{1/3} P^{2/3} Q^{1/3})^{3/4})`. -/
def K_interior : ℝ := (Matrix.trace sandwichPower34).re

theorem sandwichPower34_spec_and_bound :
    IsPSD sandwichPower34 ∧
    sandwichPower34 ^ 4 = sandwichInner34 ^ 3 ∧
    0 < K_interior ∧ K_interior < 43 / 100 := by
  have hA_psd : IsPSD coreMat34 := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [coreMat34, conjTranspose_apply]
    · by_cases hv : v = 0
      · subst hv; simp [vecQuad_vec_zero]
      · apply le_of_lt
        have hcore_eq : coreMat34 =
            !![((1060 / 25 : ℝ) : ℂ), ((870 / 25 : ℝ) : ℂ);
               ((870 / 25 : ℝ) : ℂ), ((865 / 25 : ℝ) : ℂ)] := by
          ext i j; fin_cases i <;> fin_cases j <;> norm_num [coreMat34]
        rw [hcore_eq]
        exact pos_quad_of_det_pos (by norm_num) (by norm_num) v hv
  have hs109_pos : 0 < Real.sqrt 109 := Real.sqrt_pos.mpr (by norm_num)
  have hs109_sq : Real.sqrt 109 * Real.sqrt 109 = 109 := Real.mul_self_sqrt (by norm_num)
  have hB_psd : IsPSD coreMat34_half :=
    (hA_psd.add ((isPSD_one 2).smul_real (by norm_num))).smul_real
      (div_nonneg zero_le_one (le_of_lt hs109_pos))
  have hB_sq : coreMat34_half * coreMat34_half = coreMat34 := by
    unfold coreMat34_half
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hCH : (coreMat34 + (16 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (coreMat34 + (16 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((109 : ℝ) : ℂ) • coreMat34 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [coreMat34, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hCH, smul_smul]
    have h1_r : (1 / Real.sqrt 109 : ℝ) * (1 / Real.sqrt 109 : ℝ) * 109 = 1 := by
      calc
        (1 / Real.sqrt 109) * (1 / Real.sqrt 109) * 109
            = 109 / (Real.sqrt 109 * Real.sqrt 109) := by ring
        _ = 1 := by rw [hs109_sq]; norm_num
    have h1 : (((1 / Real.sqrt 109 : ℝ) : ℂ) * ((1 / Real.sqrt 109 : ℝ) : ℂ)) *
        ((109 : ℝ) : ℂ) = 1 := by
      exact_mod_cast h1_r
    rw [h1, one_smul]
  set w := Real.sqrt (Real.sqrt 109 + 8)
  have hw_arg : 0 < Real.sqrt 109 + 8 := by linarith
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hw_arg
  have hw_sq : w * w = Real.sqrt 109 + 8 := Real.mul_self_sqrt (le_of_lt hw_arg)
  have hC_psd : IsPSD coreMat34_quarter :=
    (hB_psd.add ((isPSD_one 2).smul_real (by norm_num))).smul_real
      (div_nonneg zero_le_one (le_of_lt hw_pos))
  have hAB_rel : coreMat34 + (16 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Real.sqrt 109 : ℝ) : ℂ) • coreMat34_half := by
    unfold coreMat34_half
    rw [smul_smul]
    have h1_r : Real.sqrt 109 * (1 / Real.sqrt 109) = 1 := by
      field_simp [ne_of_gt hs109_pos]
    have h1 : ((Real.sqrt 109 : ℝ) : ℂ) * ((1 / Real.sqrt 109 : ℝ) : ℂ) = 1 := by
      exact_mod_cast h1_r
    rw [h1, one_smul]
  have hC_sq : coreMat34_quarter * coreMat34_quarter = coreMat34_half := by
    unfold coreMat34_quarter
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hCH2 : (coreMat34_half + (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (coreMat34_half + (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (((Real.sqrt 109 + 8 : ℝ) : ℂ)) • coreMat34_half := by
      calc
        (coreMat34_half + (4 : ℂ) • 1) * (coreMat34_half + (4 : ℂ) • 1)
            = (coreMat34_half * coreMat34_half + (16 : ℂ) • 1) +
              (8 : ℂ) • coreMat34_half := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_one, Matrix.one_mul]
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        _ = ((Real.sqrt 109 : ℝ) : ℂ) • coreMat34_half + (8 : ℂ) • coreMat34_half := by
          rw [hB_sq, hAB_rel]
        _ = (((Real.sqrt 109 + 8 : ℝ) : ℂ)) • coreMat34_half := by
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
            Complex.ofReal_ofNat]
          ring
    rw [hCH2, smul_smul]
    have h1_r : (1 / w) * (1 / w) * (Real.sqrt 109 + 8) = 1 := by
      rw [← hw_sq]
      field_simp [ne_of_gt hw_pos]
    have h1 : (((1 / w : ℝ) : ℂ) * ((1 / w : ℝ) : ℂ)) * (((Real.sqrt 109 + 8 : ℝ) : ℂ)) = 1 := by
      exact_mod_cast h1_r
    rw [h1, one_smul]
  have hC3_psd : IsPSD (coreMat34_quarter * coreMat34_quarter * coreMat34_quarter) := by
    have hc := hC_psd.conj coreMat34_quarter
    rwa [hC_psd.1.eq] at hc
  have hR_psd : IsPSD sandwichPower34 :=
    hC3_psd.smul_real (by norm_num)
  have hC4 : coreMat34_quarter ^ 4 = coreMat34 := by
    calc
      coreMat34_quarter ^ 4 =
          (coreMat34_quarter * coreMat34_quarter) * (coreMat34_quarter * coreMat34_quarter) := by
        simp [pow_succ, Matrix.mul_assoc]
      _ = coreMat34_half * coreMat34_half := by rw [hC_sq]
      _ = coreMat34 := hB_sq
  have hpow4 : sandwichPower34 ^ 4 = sandwichInner34 ^ 3 := by
    have hc3_eq : coreMat34_quarter * coreMat34_quarter * coreMat34_quarter =
        coreMat34_quarter ^ 3 := by simp [pow_succ, Matrix.mul_assoc]
    unfold sandwichPower34
    rw [hc3_eq, smul_pow, ← pow_mul, show 3 * 4 = 4 * 3 by norm_num, pow_mul, hC4]
    rw [sandwichInner34_eq_core, smul_pow]
    congr 1
    have hpow_r : (1 / 65 : ℝ) ^ 4 = (1 / cbrt65 ^ 4 : ℝ) ^ 3 := by
      have hc3 := cbrt65_pow_three
      have h12 : (cbrt65 ^ 4) ^ 3 = (cbrt65 ^ 3) ^ 4 := by ring
      calc
        (1 / 65 : ℝ) ^ 4 = 1 / (65 ^ 4) := by ring
        _ = 1 / ((cbrt65 ^ 3) ^ 4) := by rw [hc3]
        _ = 1 / ((cbrt65 ^ 4) ^ 3) := by rw [h12]
        _ = (1 / cbrt65 ^ 4) ^ 3 := by ring
    exact_mod_cast hpow_r
  have htrI : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ) = ((2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.one_apply]
    norm_num
  have htrA : Matrix.trace coreMat34 = ((77 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, coreMat34,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have htrB : Matrix.trace coreMat34_half = ((Real.sqrt 109 : ℝ) : ℂ) := by
    unfold coreMat34_half
    rw [trace_smul, trace_add, htrA, trace_smul, htrI]
    simp only [smul_eq_mul]
    have hr : (1 / Real.sqrt 109 : ℝ) * (77 + 16 * 2) = Real.sqrt 109 := by
      calc
        (1 / Real.sqrt 109) * (77 + 16 * 2) = 109 / Real.sqrt 109 := by ring
        _ = (Real.sqrt 109 * Real.sqrt 109) / Real.sqrt 109 := by rw [hs109_sq]
        _ = Real.sqrt 109 := mul_div_cancel_right₀ _ (ne_of_gt hs109_pos)
    have h16 : (16 : ℂ) = ((16 : ℝ) : ℂ) := by norm_num
    rw [h16]
    exact_mod_cast hr
  have htrC : Matrix.trace coreMat34_quarter = ((w : ℝ) : ℂ) := by
    unfold coreMat34_quarter
    rw [trace_smul, trace_add, htrB, trace_smul, htrI]
    simp only [smul_eq_mul]
    have hr : (1 / w : ℝ) * (Real.sqrt 109 + 4 * 2) = w := by
      calc
        (1 / w) * (Real.sqrt 109 + 4 * 2) = (Real.sqrt 109 + 8) / w := by ring
        _ = (w * w) / w := by rw [hw_sq]
        _ = w := mul_div_cancel_right₀ _ (ne_of_gt hw_pos)
    have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [h4]
    exact_mod_cast hr
  have hBC_rel : coreMat34_half + (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((w : ℝ) : ℂ) • coreMat34_quarter := by
    unfold coreMat34_quarter
    rw [smul_smul]
    have h1_r : w * (1 / w) = 1 := by field_simp [ne_of_gt hw_pos]
    have h1 : ((w : ℝ) : ℂ) * ((1 / w : ℝ) : ℂ) = 1 := by exact_mod_cast h1_r
    rw [h1, one_smul]
  have hC3_lin : coreMat34_quarter * coreMat34_quarter * coreMat34_quarter =
      (((Real.sqrt 109 + 4 : ℝ) : ℂ)) • coreMat34_quarter -
      (((4 * w : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hC_sq]
    have hB_eq : coreMat34_half =
        ((w : ℝ) : ℂ) • coreMat34_quarter - (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      eq_sub_of_add_eq hBC_rel
    calc
      coreMat34_half * coreMat34_quarter
          = (((w : ℝ) : ℂ) • coreMat34_quarter - (4 : ℂ) • 1) * coreMat34_quarter := by
            conv_lhs => rw [hB_eq]
      _ = ((w : ℝ) : ℂ) • (coreMat34_quarter * coreMat34_quarter) -
          (4 : ℂ) • coreMat34_quarter := by
            rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = ((w : ℝ) : ℂ) • (((w : ℝ) : ℂ) • coreMat34_quarter - (4 : ℂ) • 1) -
          (4 : ℂ) • coreMat34_quarter := by rw [hC_sq, hB_eq]
      _ = (((Real.sqrt 109 + 4 : ℝ) : ℂ)) • coreMat34_quarter -
          (((4 * w : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast
            have hw2c : (w : ℂ) * (w : ℂ) = ((Real.sqrt 109 : ℂ) + 8) := by
              exact_mod_cast hw_sq
            linear_combination (coreMat34_quarter i j) * hw2c
  have hK_val : K_interior = (Real.sqrt 109 - 4) * w / 65 := by
    unfold K_interior sandwichPower34
    rw [hC3_lin, trace_smul, trace_sub, trace_smul, trace_smul, htrC, htrI]
    simp only [smul_eq_mul]
    have hr : (1 / 65 : ℝ) * ((Real.sqrt 109 + 4) * w - (4 * w) * 2) =
        (Real.sqrt 109 - 4) * w / 65 := by ring
    have hcast : ((1 / 65 : ℝ) : ℂ) *
        ((((Real.sqrt 109 + 4 : ℝ) : ℂ) * ((w : ℝ) : ℂ)) -
         (((4 * w : ℝ) : ℂ) * ((2 : ℝ) : ℂ))) =
        (((Real.sqrt 109 - 4) * w / 65 : ℝ) : ℂ) := by
      exact_mod_cast hr
    rw [hcast, Complex.ofReal_re]
  rw [hK_val]
  have hs109_gt10 : 10 < Real.sqrt 109 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hK_pos : 0 < (Real.sqrt 109 - 4) * w / 65 :=
    div_pos (mul_pos (by linarith) hw_pos) (by norm_num)
  have hK_lt : (Real.sqrt 109 - 4) * w / 65 < 43 / 100 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 65)]
    have hrhs : (43 / 100 : ℝ) * 65 = 559 / 20 := by norm_num
    rw [hrhs]
    have h61 : 24400 * Real.sqrt 109 < 261281 := by
      have hsq_lt : (24400 * Real.sqrt 109) ^ 2 < (261281 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt
    have hprod_sq : ((Real.sqrt 109 - 4) * w) ^ 2 < (559 / 20 : ℝ) ^ 2 := by
      have hexp : ((Real.sqrt 109 - 4) * w) ^ 2 = 128 + 61 * Real.sqrt 109 := by
        calc
          ((Real.sqrt 109 - 4) * w) ^ 2 = (Real.sqrt 109 - 4) ^ 2 * (w * w) := by ring
          _ = (Real.sqrt 109 * Real.sqrt 109 - 8 * Real.sqrt 109 + 16) *
              (Real.sqrt 109 + 8) := by rw [hw_sq]; ring
          _ = (125 - 8 * Real.sqrt 109) * (Real.sqrt 109 + 8) := by rw [hs109_sq]; ring
          _ = 1000 + 61 * Real.sqrt 109 - 8 * (Real.sqrt 109 * Real.sqrt 109) := by ring
          _ = 128 + 61 * Real.sqrt 109 := by rw [hs109_sq]; ring
      rw [hexp]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hprod_sq
  exact ⟨hR_psd, hpow4, hK_pos, hK_lt⟩

/-! ## 3. Main Interior Separation Theorem (`J(1/2, 3/4) > max(J(1/2, 1/2), J(1/2, 1))`) -/

/-- Critical obstruction exponent `J(z) = -log K(1/2, z) / (1 + z)` at the three test points. -/
def J_sandwich : ℝ := -Real.log K_sandwich / (1 + 1 / 2)
def J_interior : ℝ := -Real.log K_interior / (1 + 3 / 4)
def J_chernoff : ℝ := -Real.log K_chernoff / (1 + 1)

/-- Main Theorem (`Q11 Main VII §2`): For the explicit 2D full-rank rational target `(P, Q)`,
    the interior critical exponent `J(1/2, 3/4)` at `z = 3/4` strictly exceeds BOTH the
    sandwiched boundary `J(1/2, 1/2)` (`z = 1/2`) and the Chernoff boundary `J(1/2, 1)` (`z = 1`).
    Consequently, for every positive exponent `B > 0`, the true asymptotic conversion rate bound
    `B / J_interior` is strictly sharper than the minimum of the two boundary bounds! -/
theorem rationalTarget_strict_interior_separation :
    IsFaithfulExperiment rationalTargetExp ∧
    swapUnitary * targetP * swapUnitaryᴴ = targetQ ∧
    J_sandwich < J_interior ∧
    J_chernoff < J_interior ∧
    (∀ B : ℝ, 0 < B → B / J_interior < min (B / J_sandwich) (B / J_chernoff)) := by
  obtain ⟨_, hKs_pos, hKs_sq⟩ := sandwichRootHalf_isPSDSqrt_and_val
  obtain ⟨_, _, hKi_pos, hKi_lt⟩ := sandwichPower34_spec_and_bound
  have hKc_eq := K_chernoff_eq
  have hKc_pos : 0 < K_chernoff := by rw [hKc_eq]; norm_num
  have hJs_simp : J_sandwich = (-2 / 3 : ℝ) * Real.log K_sandwich := by
    unfold J_sandwich; ring
  have hJi_simp : J_interior = (-4 / 7 : ℝ) * Real.log K_interior := by
    unfold J_interior; ring
  have hJc_simp : J_chernoff = (-1 / 2 : ℝ) * Real.log K_chernoff := by
    unfold J_chernoff; ring
  -- 1) Compare J_sandwich < J_interior via (43/100)^12 < (K_sandwich^2)^7
  have hrat_sand : (43 / 100 : ℝ) ^ 12 < (K_sandwich ^ 2) ^ 7 := by
    rw [hKs_sq]; norm_num
  have hpow_sand : K_interior ^ 12 < K_sandwich ^ 14 := by
    have h1 : K_interior ^ 12 < (43 / 100 : ℝ) ^ 12 :=
      pow_lt_pow_left₀ hKi_lt (le_of_lt hKi_pos) (by norm_num)
    have h2 : (K_sandwich ^ 2) ^ 7 = K_sandwich ^ 14 := by ring
    linarith
  have hlog_sand : 12 * Real.log K_interior < 14 * Real.log K_sandwich := by
    have hl := Real.log_lt_log (pow_pos hKi_pos 12) hpow_sand
    simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  have hJ_sand : J_sandwich < J_interior := by
    rw [hJs_simp, hJi_simp]; linarith
  -- 2) Compare J_chernoff < J_interior via (43/100)^8 < K_chernoff^7
  have hrat_cher : (43 / 100 : ℝ) ^ 8 < K_chernoff ^ 7 := by
    rw [hKc_eq]; norm_num
  have hpow_cher : K_interior ^ 8 < K_chernoff ^ 7 :=
    lt_trans (pow_lt_pow_left₀ hKi_lt (le_of_lt hKi_pos) (by norm_num)) hrat_cher
  have hlog_cher : 8 * Real.log K_interior < 7 * Real.log K_chernoff := by
    have hl := Real.log_lt_log (pow_pos hKi_pos 8) hpow_cher
    simpa only [Real.log_pow, Nat.cast_ofNat] using hl
  have hJ_cher : J_chernoff < J_interior := by
    rw [hJc_simp, hJi_simp]; linarith
  have hJs_pos : 0 < J_sandwich := by
    rw [hJs_simp]
    have hKs_lt1 : K_sandwich < 1 := by nlinarith [hKs_sq, hKs_pos]
    have hln : Real.log K_sandwich < 0 := Real.log_neg hKs_pos hKs_lt1
    linarith
  have hJc_pos : 0 < J_chernoff := by
    rw [hJc_simp]
    have hKc_lt1 : K_chernoff < 1 := by rw [hKc_eq]; norm_num
    have hln : Real.log K_chernoff < 0 := Real.log_neg hKc_pos hKc_lt1
    linarith
  refine ⟨rationalTarget_isFaithful, swapUnitary_conj_targetP, hJ_sand, hJ_cher, ?_⟩
  intro B hB
  rw [lt_min_iff]
  exact ⟨div_lt_div_of_pos_left hB hJs_pos hJ_sand,
         div_lt_div_of_pos_left hB hJc_pos hJ_cher⟩

end QuantumUnified.CoherenceJump
