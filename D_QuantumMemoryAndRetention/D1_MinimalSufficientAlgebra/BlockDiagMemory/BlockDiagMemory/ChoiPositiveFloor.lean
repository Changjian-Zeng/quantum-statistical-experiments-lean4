import BlockDiagMemory.Basic

/-!
# Choi-Jamiolkowski Isomorphism and Zero-Error Positive-Floor Channel Correction

This module establishes the bidirectional Choi-Jamiolkowski characterization of finite-dimensional
quantum channels (`CPTPMap`) and the universal zero-error two-state positive-floor Hermitian
perturbation theorem:

1. **Choi Matrix and Output Partial Trace**:
   * `choiMatrix Λ` on `Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ`, with explicit equivalence to the
     matrix-unit Kronecker expansion `∑_{i, j} E_{i, j} ⊗ Λ(E_{i, j})` (`choiMatrix_eq_sum_kronecker`).
   * `partialTraceOut J` over the output index `idx₂`, satisfying
     `partialTraceOut (choiMatrix Λ) i j = (Λ (Matrix.single i j 1)).trace`.
2. **Bidirectional Choi-Jamiolkowski Characterization (`choi_cptp_iff`)**:
   * A `ℂ`-linear map `Λ : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ` satisfies
     `(choiMatrix Λ).PosSemidef ∧ partialTraceOut (choiMatrix Λ) = 1` if and only if there exists
     a finite-Kraus `Φ : CPTPMap idx₁ idx₂` such that `∀ H, Φ.apply H = Λ H`.
3. **Depolarizing Positive-Floor Lemma (`choiMatrix_convexComb_depolarizing_floor`)**:
   * Mixing any `Φ₀ : CPTPMap idx₁ idx₂` with weight `ζ ∈ [0, 1]` of `CPTPMap.depolarizing`
     guarantees the uniform Choi positive floor `((ζ / |idx₂|) : ℂ) • 1 ≤ choiMatrix Λ.apply`.
4. **Zero-Error Two-State Positive-Floor Correction Theorem
   (`choi_positive_floor_two_state_correction`)**:
   * Whenever `((c₀ : ℂ) • 1) ≤ choiMatrix Λ.apply` (`c₀ > 0`), `(L₀, L₁)` are biorthogonal
     Hermitian readout operators (`Tr(L_a ρ_b) = δ_{a, b}`), and the trace-zero Hermitian
     residuals `Δ₀ = C_tar - Λ(ρ₀)`, `Δ₁ = D_tar - Λ(ρ₁)` satisfy the Choi quadratic-form bound
     `|(star v ⬝ᵥ (choiMatrix Φ_corr *ᵥ v)).re| ≤ c₀ * (star v ⬝ᵥ v).re`, the corrected map
     `H ↦ Λ(H) + Tr(L₀ H) • Δ₀ + Tr(L₁ H) • Δ₁` is a genuine `CPTPMap` achieving exact zero-error
     outputs `Λ_tilde(ρ₀) = C_tar` and `Λ_tilde(ρ₁) = D_tar`.
   * Dimension-free Loewner/PSD-difference bound (`choi_positive_floor_two_state_correction_of_psd_diff`)
     yielding the sharp `c_L * (‖Δ₀‖₁ + ‖Δ₁‖₁) ≤ c₀` criterion.
-/

noncomputable section

namespace BlockDiagMemory

open Matrix BigOperators ComplexConjugate
open scoped MatrixOrder ComplexOrder Kronecker

/-! ## 1. Choi-Jamiolkowski Matrix and Partial Trace over Output -/

/-- The Choi-Jamiolkowski matrix `J(Λ) ∈ M_{idx₁ × idx₂}(ℂ)` of a map
`Λ : Matrix idx₁ idx₁ ℂ → Matrix idx₂ idx₂ ℂ`, with entries
`J(Λ) (i, a) (j, b) = Λ(E_{i, j})_{a, b}`. -/
def choiMatrix {idx₁ idx₂ : Type*} [DecidableEq idx₁]
    (Λ : Matrix idx₁ idx₁ ℂ → Matrix idx₂ idx₂ ℂ) :
    Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ :=
  Matrix.of fun p q => Λ (Matrix.single p.1 q.1 1) p.2 q.2

@[simp]
lemma choiMatrix_apply {idx₁ idx₂ : Type*} [DecidableEq idx₁]
    (Λ : Matrix idx₁ idx₁ ℂ → Matrix idx₂ idx₂ ℂ) (p q : idx₁ × idx₂) :
    choiMatrix Λ p q = Λ (Matrix.single p.1 q.1 1) p.2 q.2 := rfl

/-- Explicit equivalence with the standard Kronecker sum `J(Λ) = ∑_{i, j} E_{i, j} ⊗ Λ(E_{i, j})`. -/
lemma choiMatrix_eq_sum_kronecker {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    (Λ : Matrix idx₁ idx₁ ℂ → Matrix idx₂ idx₂ ℂ) :
    choiMatrix Λ = ∑ i : idx₁, ∑ j : idx₁,
      Matrix.kroneckerMap (· * ·) (Matrix.single i j (1 : ℂ)) (Λ (Matrix.single i j 1)) := by
  ext ⟨i₀, a₀⟩ ⟨j₀, b₀⟩
  simp only [choiMatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hi]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))

lemma choiMatrix_add {idx₁ idx₂ : Type*} [DecidableEq idx₁]
    (Λ₁ Λ₂ : Matrix idx₁ idx₁ ℂ → Matrix idx₂ idx₂ ℂ) :
    choiMatrix (fun H => Λ₁ H + Λ₂ H) = choiMatrix Λ₁ + choiMatrix Λ₂ := by
  ext p q
  simp [choiMatrix_apply]

lemma choiMatrix_smul {idx₁ idx₂ : Type*} [DecidableEq idx₁]
    (c : ℂ) (Λ : Matrix idx₁ idx₁ ℂ → Matrix idx₂ idx₂ ℂ) :
    choiMatrix (fun H => c • Λ H) = c • choiMatrix Λ := by
  ext p q
  simp [choiMatrix_apply]

/-- Partial trace `Tr_{idx₂}(J)` over the output space `idx₂`. -/
def partialTraceOut {idx₁ idx₂ : Type*} [Fintype idx₂]
    (J : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ) : Matrix idx₁ idx₁ ℂ :=
  Matrix.of fun i j => ∑ a : idx₂, J (i, a) (j, a)

@[simp]
lemma partialTraceOut_apply {idx₁ idx₂ : Type*} [Fintype idx₂]
    (J : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ) (i j : idx₁) :
    partialTraceOut J i j = ∑ a : idx₂, J (i, a) (j, a) := rfl

lemma partialTraceOut_add {idx₁ idx₂ : Type*} [Fintype idx₂]
    (J₁ J₂ : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ) :
    partialTraceOut (J₁ + J₂) = partialTraceOut J₁ + partialTraceOut J₂ := by
  ext i j
  simp [partialTraceOut_apply, Finset.sum_add_distrib]

lemma partialTraceOut_choiMatrix_apply {idx₁ idx₂ : Type*} [DecidableEq idx₁] [Fintype idx₂]
    (Λ : Matrix idx₁ idx₁ ℂ → Matrix idx₂ idx₂ ℂ) (i j : idx₁) :
    partialTraceOut (choiMatrix Λ) i j = (Λ (Matrix.single i j 1)).trace := by
  simp [partialTraceOut_apply, choiMatrix_apply, Matrix.trace, Matrix.diag]

/-- Matrix-unit basis expansion `H = ∑ i, ∑ j, H i j • Matrix.single i j 1`. -/
lemma matrix_eq_sum_single_basis {idx : Type*} [Fintype idx] [DecidableEq idx]
    (H : Matrix idx idx ℂ) :
    H = ∑ i : idx, ∑ j : idx, H i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ b))
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ a))

/-! ## 2. Bidirectional Choi-Jamiolkowski Characterization of `CPTPMap` -/

/-- For any finite-Kraus completely positive map `Φ : CPMap idx₁ idx₂`, its Choi matrix is the
sum of rank-one outer products of its vectorized Kraus operators. -/
lemma CPMap.choiMatrix_eq_sum_vecProj {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] (Φ : CPMap idx₁ idx₂) :
    choiMatrix Φ.apply =
      ∑ r : Fin Φ.krausLen, vecProj (fun p : idx₁ × idx₂ => Φ.kraus r p.2 p.1) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiMatrix_apply, CPMap.apply, Matrix.sum_apply, vecProj_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro y _ hyi; simp [hyi.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  · intro x _ hxj
    have hzero : (∑ y : idx₁, Φ.kraus r a y * (if i = y ∧ j = x then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hxj.symm]
    rw [hzero, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j))

lemma CPMap.choiMatrix_posSemidef {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] (Φ : CPMap idx₁ idx₂) :
    (choiMatrix Φ.apply).PosSemidef := by
  rw [Φ.choiMatrix_eq_sum_vecProj]
  exact Matrix.posSemidef_sum _ fun r _ => vecProj_posSemidef _

lemma CPTPMap.choiMatrix_posSemidef {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] (Φ : CPTPMap idx₁ idx₂) :
    (choiMatrix Φ.apply).PosSemidef :=
  Φ.toCPMap.choiMatrix_posSemidef

lemma CPTPMap.partialTraceOut_choiMatrix {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] (Φ : CPTPMap idx₁ idx₂) :
    partialTraceOut (choiMatrix Φ.apply) = 1 := by
  ext i j
  rw [partialTraceOut_choiMatrix_apply, Φ.apply_trace]
  simp only [Matrix.trace, Matrix.diag, Matrix.single_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik; simp [Ne.symm hij]
    · simp [hik]

/-- **Choi-Jamiolkowski Synthesis Theorem**: any `ℂ`-linear map
`Λ : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ` whose Choi matrix is positive semidefinite
and has unit output partial trace `partialTraceOut (choiMatrix Λ) = 1` is realized by an
explicit finite-Kraus `CPTPMap`. -/
theorem exists_cptpMap_of_choi {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂]
    (Λ : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ)
    (hJ : (choiMatrix Λ).PosSemidef)
    (hTr : partialTraceOut (choiMatrix Λ) = 1) :
    ∃ Φ : CPTPMap idx₁ idx₂, ∀ H : Matrix idx₁ idx₁ ℂ, Φ.apply H = Λ H := by
  let S := CFC.sqrt (choiMatrix Λ)
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (choiMatrix Λ))
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = choiMatrix Λ := CFC.sqrt_mul_sqrt_self (choiMatrix Λ) hJ.nonneg
  let e := (Fintype.equivFin (idx₁ × idx₂)).symm
  let K : Fin (Fintype.card (idx₁ × idx₂)) → Matrix idx₂ idx₁ ℂ :=
    fun r => Matrix.of fun a i => S (i, a) (e r)
  have hTP : ∑ r : Fin (Fintype.card (idx₁ × idx₂)), (K r)ᴴ * K r = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ a : idx₂,
        (∑ r : Fin (Fintype.card (idx₁ × idx₂)), star (S (i, a) (e r)) * S (j, a) (e r)) =
          choiMatrix Λ (j, a) (i, a) := by
      intro a
      rw [← (Fintype.equivFin (idx₁ × idx₂)).sum_comp]
      simp only [e, Equiv.symm_apply_apply]
      calc ∑ q : idx₁ × idx₂, star (S (i, a) q) * S (j, a) q
          = ∑ q : idx₁ × idx₂, S (j, a) q * Sᴴ q (i, a) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Matrix.conjTranspose_apply, mul_comm]
        _ = (S * S) (j, a) (i, a) := by rw [hS_herm.eq]; rfl
        _ = choiMatrix Λ (j, a) (i, a) := by rw [hSS]
    simp_rw [hinner]
    have hpt : (∑ a : idx₂, choiMatrix Λ (j, a) (i, a)) = (1 : Matrix idx₁ idx₁ ℂ) j i := by
      rw [← hTr]; rfl
    rw [hpt]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]
  let Φ : CPTPMap idx₁ idx₂ :=
    { krausLen := Fintype.card (idx₁ × idx₂)
      kraus := K
      trace_preserving := hTP }
  refine ⟨Φ, fun H => ?_⟩
  have h_basis : ∀ i₀ j₀ : idx₁,
      Φ.apply (Matrix.single i₀ j₀ 1) = Λ (Matrix.single i₀ j₀ 1) := by
    intro i₀ j₀
    ext a b
    change (∑ r : Fin (Fintype.card (idx₁ × idx₂)),
      K r * Matrix.single i₀ j₀ (1 : ℂ) * (K r)ᴴ) a b = choiMatrix Λ (i₀, a) (j₀, b)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, K, Matrix.of_apply]
    have hterm : ∀ r : Fin (Fintype.card (idx₁ × idx₂)),
        (∑ x : idx₁, (∑ y : idx₁, S (y, a) (e r) * (if i₀ = y ∧ j₀ = x then (1 : ℂ) else 0)) *
          star (S (x, b) (e r))) =
        S (i₀, a) (e r) * S (e r) (j₀, b) := by
      intro r
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single i₀]
        · simp only [and_self, ↓reduceIte, mul_one]
          have hst : star (S (j₀, b) (e r)) = S (e r) (j₀, b) := by
            change Sᴴ (e r) (j₀, b) = S (e r) (j₀, b)
            rw [hS_herm.eq]
          rw [hst]
        · intro y _ hy; simp [hy.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
      · intro x _ hx
        have hz : (∑ y : idx₁, S (y, a) (e r) * (if i₀ = y ∧ j₀ = x then (1 : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_
          simp [hx.symm]
        rw [hz, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
    simp_rw [hterm]
    rw [← (Fintype.equivFin (idx₁ × idx₂)).sum_comp]
    simp only [e, Equiv.symm_apply_apply]
    calc ∑ q : idx₁ × idx₂, S (i₀, a) q * S q (j₀, b)
        = (S * S) (i₀, a) (j₀, b) := rfl
      _ = choiMatrix Λ (i₀, a) (j₀, b) := by rw [hSS]
  conv_lhs => rw [matrix_eq_sum_single_basis H]
  conv_rhs => rw [matrix_eq_sum_single_basis H]
  change Φ.toLinearMap (∑ i : idx₁, ∑ j : idx₁, H i j • Matrix.single i j 1) =
    Λ (∑ i : idx₁, ∑ j : idx₁, H i j • Matrix.single i j 1)
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change H i j • Φ.apply (Matrix.single i j 1) = H i j • Λ (Matrix.single i j 1)
  rw [h_basis i j]

/-- **Bidirectional Choi-Jamiolkowski Theorem**:
For any `ℂ`-linear map `Λ : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ`,
`(choiMatrix Λ).PosSemidef ∧ partialTraceOut (choiMatrix Λ) = 1` holds if and only if
`Λ` is the action of a finite-Kraus `CPTPMap`. -/
theorem choi_cptp_iff {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂]
    (Λ : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ) :
    ((choiMatrix Λ).PosSemidef ∧ partialTraceOut (choiMatrix Λ) = 1) ↔
      ∃ Φ : CPTPMap idx₁ idx₂, ∀ H : Matrix idx₁ idx₁ ℂ, Φ.apply H = Λ H := by
  constructor
  · rintro ⟨hJ, hTr⟩
    exact exists_cptpMap_of_choi Λ hJ hTr
  · rintro ⟨Φ, hΦ⟩
    have hEq : choiMatrix (⇑Λ) = choiMatrix Φ.apply := by
      ext p q; simp [choiMatrix_apply, hΦ]
    rw [hEq]
    exact ⟨Φ.choiMatrix_posSemidef, Φ.partialTraceOut_choiMatrix⟩

/-! ## 3. Depolarizing Choi Matrix and Positive-Floor Mixing -/

/-- The Choi matrix of the complete depolarizing channel is `(|idx₂|⁻¹ : ℂ) • I`. -/
lemma choiMatrix_depolarizing {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    [Fintype idx₂] [DecidableEq idx₂] [Nonempty idx₂] :
    choiMatrix (CPTPMap.depolarizing idx₁ idx₂).apply =
      ((1 / (Fintype.card idx₂ : ℝ) : ℝ) : ℂ) • (1 : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiMatrix_apply, CPTPMap.depolarizing_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Prod.mk.injEq]
  have htr : (Matrix.single i j (1 : ℂ)).trace = if i = j then (1 : ℂ) else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  rw [htr]
  by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]

/-- Mixing any `Φ₀ : CPTPMap idx₁ idx₂` with weight `ζ ∈ [0, 1]` of `CPTPMap.depolarizing`
yields a uniform Choi positive floor `(ζ / |idx₂|) • I ≤ choiMatrix Λ.apply`. -/
theorem choiMatrix_convexComb_depolarizing_floor {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂] [Nonempty idx₂]
    (Φ₀ : CPTPMap idx₁ idx₂) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    LoewnerLE (((ζ / (Fintype.card idx₂ : ℝ) : ℝ) : ℂ) •
        (1 : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ))
      (choiMatrix (CPTPMap.convexComb Φ₀ (CPTPMap.depolarizing idx₁ idx₂) ζ hζ0 hζ1).apply) := by
  have hEq : choiMatrix (CPTPMap.convexComb Φ₀ (CPTPMap.depolarizing idx₁ idx₂) ζ hζ0 hζ1).apply =
      ((1 - ζ : ℝ) : ℂ) • choiMatrix Φ₀.apply +
      (((ζ / (Fintype.card idx₂ : ℝ) : ℝ) : ℂ) • (1 : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ)) := by
    have hfun : (CPTPMap.convexComb Φ₀ (CPTPMap.depolarizing idx₁ idx₂) ζ hζ0 hζ1).apply =
        fun H => ((1 - ζ : ℝ) : ℂ) • Φ₀.apply H +
          (ζ : ℂ) • (CPTPMap.depolarizing idx₁ idx₂).apply H := by
      funext H
      exact CPTPMap.convexComb_apply Φ₀ (CPTPMap.depolarizing idx₁ idx₂) ζ hζ0 hζ1 H
    rw [hfun, choiMatrix_add, choiMatrix_smul, choiMatrix_smul, choiMatrix_depolarizing, smul_smul]
    congr 2
    push_cast
    ring
  rw [LoewnerLE, hEq, add_sub_cancel_right]
  have h1ζ : (0 : ℂ) ≤ ((1 - ζ : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hζ1
  exact Φ₀.choiMatrix_posSemidef.smul h1ζ

/-! ## 4. Zero-Error Two-State Positive-Floor Hermitian Correction Theorem -/

/-- Bundled `ℂ`-linear rank-two Hermitian correction map
`Φ_corr(H) = Tr(L₀ H) • Δ₀ + Tr(L₁ H) • Δ₁`. -/
def twoStateCorrectionLinearMap {idx₁ idx₂ : Type*} [Fintype idx₁]
    (L₀ L₁ : Matrix idx₁ idx₁ ℂ) (Δ₀ Δ₁ : Matrix idx₂ idx₂ ℂ) :
    Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ where
  toFun := fun H => (L₀ * H).trace • Δ₀ + (L₁ * H).trace • Δ₁
  map_add' := fun X Y => by
    simp only [Matrix.mul_add, Matrix.trace_add, add_smul]
    abel
  map_smul' := fun c X => by
    simp only [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_add, smul_smul,
      smul_eq_mul]

lemma choiMatrix_rankOne_trace_smul {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    (L : Matrix idx₁ idx₁ ℂ) (Δ : Matrix idx₂ idx₂ ℂ) :
    choiMatrix (fun H : Matrix idx₁ idx₁ ℂ => (L * H).trace • Δ) =
      Matrix.kroneckerMap (· * ·) Lᵀ Δ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hmi; simp [hmi.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  · intro k _ hkj
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [hkj.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j))

lemma choiMatrix_rankOne_isHermitian {idx₁ idx₂ : Type*} [Fintype idx₁] [DecidableEq idx₁]
    {L : Matrix idx₁ idx₁ ℂ} {Δ : Matrix idx₂ idx₂ ℂ}
    (hL : L.IsHermitian) (hΔ : Δ.IsHermitian) :
    (choiMatrix (fun H : Matrix idx₁ idx₁ ℂ => (L * H).trace • Δ)).IsHermitian := by
  rw [choiMatrix_rankOne_trace_smul]
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    star_mul']
  have hL_entry : star (L i₁ i₂) = L i₂ i₁ := by
    change Lᴴ i₂ i₁ = L i₂ i₁
    rw [hL.eq]
  have hΔ_entry : star (Δ a₂ a₁) = Δ a₁ a₂ := by
    change Δᴴ a₁ a₂ = Δ a₁ a₂
    rw [hΔ.eq]
  rw [hL_entry, hΔ_entry]

lemma choiMatrix_twoStateCorrection_isHermitian {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁]
    {L₀ L₁ : Matrix idx₁ idx₁ ℂ} {Δ₀ Δ₁ : Matrix idx₂ idx₂ ℂ}
    (hL₀ : L₀.IsHermitian) (hL₁ : L₁.IsHermitian)
    (hΔ₀ : Δ₀.IsHermitian) (hΔ₁ : Δ₁.IsHermitian) :
    (choiMatrix (twoStateCorrectionLinearMap L₀ L₁ Δ₀ Δ₁)).IsHermitian := by
  change (choiMatrix (fun H => (L₀ * H).trace • Δ₀ + (L₁ * H).trace • Δ₁)).IsHermitian
  rw [choiMatrix_add]
  exact (choiMatrix_rankOne_isHermitian hL₀ hΔ₀).add (choiMatrix_rankOne_isHermitian hL₁ hΔ₁)

lemma partialTraceOut_choiMatrix_twoStateCorrection {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂]
    (L₀ L₁ : Matrix idx₁ idx₁ ℂ) {Δ₀ Δ₁ : Matrix idx₂ idx₂ ℂ}
    (hΔ₀_tr : Δ₀.trace = 0) (hΔ₁_tr : Δ₁.trace = 0) :
    partialTraceOut (choiMatrix (twoStateCorrectionLinearMap L₀ L₁ Δ₀ Δ₁)) = 0 := by
  ext i j
  rw [partialTraceOut_choiMatrix_apply]
  change ((L₀ * Matrix.single i j 1).trace • Δ₀ + (L₁ * Matrix.single i j 1).trace • Δ₁).trace = 0
  simp [Matrix.trace_add, Matrix.trace_smul, hΔ₀_tr, hΔ₁_tr]

/-- **Universal Zero-Error Two-State Positive-Floor Channel Correction Theorem**:
Given a base channel `Λ : CPTPMap idx₁ idx₂` whose Choi matrix has positive floor
`((c₀ : ℂ) • 1) ≤ choiMatrix Λ.apply` (`c₀ > 0`), biorthogonal Hermitian readout operators
`(L₀, L₁)` satisfying `Tr(L_a ρ_b) = δ_{a, b}`, and target matrices `(C_tar, D_tar)` with
Hermitian trace-zero residuals `Δ₀ = C_tar - Λ(ρ₀)` and `Δ₁ = D_tar - Λ(ρ₁)` whose correction
Choi matrix satisfies `|(star v ⬝ᵥ (choiMatrix Φ_corr *ᵥ v)).re| ≤ c₀ * (star v ⬝ᵥ v).re`
for all `v`, the corrected linear map
`H ↦ Λ.apply H + (L₀ * H).trace • Δ₀ + (L₁ * H).trace • Δ₁`
is realized by a genuine physical `CPTPMap` sending `ρ₀ ↦ C_tar` and `ρ₁ ↦ D_tar` with zero error. -/
theorem choi_positive_floor_two_state_correction {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (Λ : CPTPMap idx₁ idx₂)
    {c₀ : ℝ} (_hc₀ : 0 < c₀)
    (hfloor : LoewnerLE ((c₀ : ℂ) • (1 : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ))
      (choiMatrix Λ.apply))
    {ρ₀ ρ₁ : Matrix idx₁ idx₁ ℂ}
    {C_tar D_tar : Matrix idx₂ idx₂ ℂ}
    {L₀ L₁ : Matrix idx₁ idx₁ ℂ}
    (hL₀_herm : L₀.IsHermitian) (hL₁_herm : L₁.IsHermitian)
    (hL00 : (L₀ * ρ₀).trace = 1) (hL01 : (L₀ * ρ₁).trace = 0)
    (hL10 : (L₁ * ρ₀).trace = 0) (hL11 : (L₁ * ρ₁).trace = 1)
    (hΔ₀_herm : (C_tar - Λ.apply ρ₀).IsHermitian)
    (hΔ₁_herm : (D_tar - Λ.apply ρ₁).IsHermitian)
    (hΔ₀_tr : (C_tar - Λ.apply ρ₀).trace = 0)
    (hΔ₁_tr : (D_tar - Λ.apply ρ₁).trace = 0)
    (hquad : ∀ v : idx₁ × idx₂ → ℂ,
      |(star v ⬝ᵥ (choiMatrix
          (twoStateCorrectionLinearMap L₀ L₁ (C_tar - Λ.apply ρ₀) (D_tar - Λ.apply ρ₁)) *ᵥ v)).re| ≤
        c₀ * (star v ⬝ᵥ v).re) :
    ∃ Λ_tilde : CPTPMap idx₁ idx₂,
      (∀ H : Matrix idx₁ idx₁ ℂ,
        Λ_tilde.apply H = Λ.apply H + (L₀ * H).trace • (C_tar - Λ.apply ρ₀) +
          (L₁ * H).trace • (D_tar - Λ.apply ρ₁)) ∧
      Λ_tilde.apply ρ₀ = C_tar ∧
      Λ_tilde.apply ρ₁ = D_tar := by
  let Δ₀ := C_tar - Λ.apply ρ₀
  let Δ₁ := D_tar - Λ.apply ρ₁
  let Φ_corr := twoStateCorrectionLinearMap L₀ L₁ Δ₀ Δ₁
  let Λ_lin : Matrix idx₁ idx₁ ℂ →ₗ[ℂ] Matrix idx₂ idx₂ ℂ := Λ.toLinearMap + Φ_corr
  have hJ_sum : choiMatrix Λ_lin = choiMatrix Λ.apply + choiMatrix Φ_corr :=
    choiMatrix_add Λ.apply Φ_corr
  have hJ_psd : (choiMatrix Λ_lin).PosSemidef := by
    rw [hJ_sum]
    have hCorr_herm : (choiMatrix Φ_corr).IsHermitian :=
      choiMatrix_twoStateCorrection_isHermitian hL₀_herm hL₁_herm hΔ₀_herm hΔ₁_herm
    have hTotal_herm : (choiMatrix Λ.apply + choiMatrix Φ_corr).IsHermitian :=
      Λ.choiMatrix_posSemidef.isHermitian.add hCorr_herm
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hTotal_herm, fun v => ?_⟩
    rw [Complex.le_def]
    refine ⟨?_, (herm_quad_im_zero hTotal_herm v).symm⟩
    simp only [Complex.zero_re, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hfl_v := hfloor.re_dotProduct_nonneg v
    change 0 ≤ (star v ⬝ᵥ ((choiMatrix Λ.apply - (c₀ : ℂ) • 1) *ᵥ v)).re at hfl_v
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hfl_v
    have hvv_im : (star v ⬝ᵥ v).im = 0 := by
      rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_im]
    have hfl_v' : c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (choiMatrix Λ.apply *ᵥ v)).re := by
      linarith
    have hqv := (abs_le.mp (hquad v)).1
    linarith
  have hTr_one : partialTraceOut (choiMatrix Λ_lin) = 1 := by
    rw [hJ_sum, partialTraceOut_add, Λ.partialTraceOut_choiMatrix,
      partialTraceOut_choiMatrix_twoStateCorrection L₀ L₁ hΔ₀_tr hΔ₁_tr, add_zero]
  obtain ⟨Λ_tilde, hΛ_tilde⟩ := exists_cptpMap_of_choi Λ_lin hJ_psd hTr_one
  refine ⟨Λ_tilde, ?_, ?_, ?_⟩
  · intro H
    rw [hΛ_tilde H]
    change Λ.apply H + ((L₀ * H).trace • Δ₀ + (L₁ * H).trace • Δ₁) = _
    abel
  · rw [hΛ_tilde ρ₀]
    change Λ.apply ρ₀ + ((L₀ * ρ₀).trace • Δ₀ + (L₁ * ρ₀).trace • Δ₁) = C_tar
    rw [hL00, hL10, one_smul, zero_smul, add_zero]
    dsimp only [Δ₀]
    abel
  · rw [hΛ_tilde ρ₁]
    change Λ.apply ρ₁ + ((L₀ * ρ₁).trace • Δ₀ + (L₁ * ρ₁).trace • Δ₁) = D_tar
    rw [hL01, hL11, zero_smul, one_smul, zero_add]
    dsimp only [Δ₁]
    abel

/-! ## 5. Dimension-Free Operator/Trace-Norm Quadratic Bound for Positive-Floor Correction -/

/-- Any positive semidefinite matrix `P` is dominated in the Loewner order by `Tr(P) • I`. -/
lemma posSemidef_le_trace_smul_one {idx : Type*} [Fintype idx] [DecidableEq idx]
    {P : Matrix idx idx ℂ} (hP : P.PosSemidef) :
    LoewnerLE P ((P.trace.re : ℂ) • (1 : Matrix idx idx ℂ)) := by
  let hHerm := hP.isHermitian
  let U : Matrix idx idx ℂ := hHerm.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup idx ℂ := hHerm.eigenvectorUnitary.2
  have hUU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU_mem
  have hP_spec : P = U * diagonal (Complex.ofReal ∘ hHerm.eigenvalues) * Uᴴ := by
    have h := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hone : (1 : Matrix idx idx ℂ) = U * diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, hUU']
  have htr_eq : P.trace.re = ∑ j : idx, hHerm.eigenvalues j := by
    rw [hHerm.trace_eq_sum_eigenvalues]
    simp
  obtain ⟨ev, hev⟩ : ∃ ev : idx → ℝ, ev = hHerm.eigenvalues := ⟨_, rfl⟩
  have hev_nn : ∀ j : idx, 0 ≤ ev j := by rw [hev]; exact hP.eigenvalues_nonneg
  rw [← hev] at hP_spec htr_eq
  obtain ⟨trP, htrP⟩ : ∃ trP : ℝ, trP = P.trace.re := ⟨_, rfl⟩
  rw [← htrP] at htr_eq ⊢
  rw [LoewnerLE]
  have hdiff : ((trP : ℂ) • (1 : Matrix idx idx ℂ)) - P =
      U * diagonal (fun i : idx => ((trP - ev i : ℝ) : ℂ)) * Uᴴ := by
    rw [hone, hP_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hle : ev i ≤ trP := by
    rw [htr_eq]
    exact Finset.single_le_sum (fun j _ => hev_nn j) (Finset.mem_univ i)
  have hnn : (0 : ℝ) ≤ trP - ev i := sub_nonneg.mpr hle
  exact_mod_cast hnn

/-- If `P ≥ 0` and `-c • Q ≤ M ≤ c • Q`, then `|Re Tr(P M)| ≤ c * Re Tr(P Q)`. -/
lemma abs_trace_posSemidef_mul_le_of_loewner {idx : Type*} [Fintype idx] [DecidableEq idx]
    {P Q M : Matrix idx idx ℂ} (hP : P.PosSemidef)
    {c : ℝ} (hlo : LoewnerLE (-(c : ℂ) • Q) M) (hhi : LoewnerLE M ((c : ℂ) • Q)) :
    |(P * M).trace.re| ≤ c * (P * Q).trace.re := by
  let S := CFC.sqrt P
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have htr_cyc : ∀ X : Matrix idx idx ℂ, (S * X * Sᴴ).trace = (P * X).trace := by
    intro X
    rw [hS_herm.eq, Matrix.trace_mul_cycle S X S, hSS]
  have h1 := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hhi S)
  have h2 := loewnerLE_trace_re (loewnerLE_conjTranspose_mul_mul hlo S)
  rw [htr_cyc M, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, htr_cyc Q,
    smul_eq_mul] at h1
  rw [htr_cyc M, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, htr_cyc Q,
    smul_eq_mul] at h2
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.zero_re] at h1 h2 ⊢
    exact abs_le.mpr ⟨by linarith, h1⟩
  · have him_PQ : (P * Q).trace.im = 0 := by
      have h2cQ : (S * (((c : ℂ) • Q - M) + (M - (-(c : ℂ) • Q))) * Sᴴ).PosSemidef :=
        (hhi.add hlo).mul_mul_conjTranspose_same S
      have hsimp : ((c : ℂ) • Q - M) + (M - (-(c : ℂ) • Q)) = ((2 * c : ℝ) : ℂ) • Q := by
        ext i j; simp; push_cast; ring
      rw [hsimp, Matrix.mul_smul, Matrix.smul_mul, hS_herm.eq] at h2cQ
      have him0 := posSemidef_trace_im_zero h2cQ
      rw [Matrix.trace_smul, Matrix.trace_mul_cycle S Q S, hSS, smul_eq_mul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him0
      have h2c_ne : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc0
      exact (mul_eq_zero.mp him0).resolve_left h2c_ne
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him_PQ, mul_zero,
      sub_zero, Complex.neg_re, Complex.neg_im, neg_zero] at h1 h2
    exact abs_le.mpr ⟨by linarith, h1⟩

/-- Dimension-free Choi quadratic-form bound for a single rank-one Hermitian term
`H ↦ Tr(L H) • (P_pos - P_neg)` when `-c_L • 1 ≤ L ≤ c_L • 1` and `P_pos, P_neg ≥ 0`:
`|(star v ⬝ᵥ (choiMatrix Ψ *ᵥ v)).re| ≤ c_L * (Tr(P_pos) + Tr(P_neg)) * (star v ⬝ᵥ v).re`. -/
lemma choi_rankOne_psd_diff_quad_le {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    {L : Matrix idx₁ idx₁ ℂ} {c_L : ℝ} (hc_L : 0 ≤ c_L)
    (hL_lo : LoewnerLE (-(c_L : ℂ) • (1 : Matrix idx₁ idx₁ ℂ)) L)
    (hL_hi : LoewnerLE L ((c_L : ℂ) • (1 : Matrix idx₁ idx₁ ℂ)))
    {P_pos P_neg : Matrix idx₂ idx₂ ℂ}
    (hP_pos : P_pos.PosSemidef) (hP_neg : P_neg.PosSemidef)
    (v : idx₁ × idx₂ → ℂ) :
    |(star v ⬝ᵥ (choiMatrix (fun H => (L * H).trace • (P_pos - P_neg)) *ᵥ v)).re| ≤
      c_L * (P_pos.trace.re + P_neg.trace.re) * (star v ⬝ᵥ v).re := by
  let V : Matrix idx₂ idx₁ ℂ := Matrix.of fun a i => v (i, a)
  let M : Matrix idx₂ idx₂ ℂ := V * L * Vᴴ
  let Q : Matrix idx₂ idx₂ ℂ := V * Vᴴ
  have hquad_eq : star v ⬝ᵥ (choiMatrix (fun H => (L * H).trace • (P_pos - P_neg)) *ᵥ v) =
      ((P_pos - P_neg) * M).trace := by
    rw [choiMatrix_rankOne_trace_smul]
    simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      M, V, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hswap : (∑ i : idx₁, ∑ j : idx₁, ∑ b : idx₂,
        star (v (i, a)) * (L j i * (P_pos - P_neg) a b * v (j, b))) =
        ∑ b : idx₂, ∑ i : idx₁, ∑ j : idx₁,
        star (v (i, a)) * (L j i * (P_pos - P_neg) a b * v (j, b)) := by
      calc (∑ i : idx₁, ∑ j : idx₁, ∑ b : idx₂,
            star (v (i, a)) * (L j i * (P_pos - P_neg) a b * v (j, b)))
          = ∑ i : idx₁, ∑ b : idx₂, ∑ j : idx₁,
            star (v (i, a)) * (L j i * (P_pos - P_neg) a b * v (j, b)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ b : idx₂, ∑ i : idx₁, ∑ j : idx₁,
            star (v (i, a)) * (L j i * (P_pos - P_neg) a b * v (j, b)) :=
            Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hnorm_eq : (star v ⬝ᵥ v).re = (Vᴴ * V).trace.re := by
    rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_re, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      V, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    have : star (v (i, a)) * v (i, a) = ((‖v (i, a)‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this, Complex.ofReal_re]
  have hM_lo : LoewnerLE (-(c_L : ℂ) • Q) M := by
    have h := loewnerLE_conjTranspose_mul_mul hL_lo V
    simpa [M, Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_one] using h
  have hM_hi : LoewnerLE M ((c_L : ℂ) • Q) := by
    have h := loewnerLE_conjTranspose_mul_mul hL_hi V
    simpa [M, Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using h
  have hpos_bd := abs_trace_posSemidef_mul_le_of_loewner hP_pos hM_lo hM_hi
  have hneg_bd := abs_trace_posSemidef_mul_le_of_loewner hP_neg hM_lo hM_hi
  have hPQ_le : ∀ {P : Matrix idx₂ idx₂ ℂ} (_hP : P.PosSemidef),
      (P * Q).trace.re ≤ P.trace.re * (star v ⬝ᵥ v).re := by
    intro P hP
    have hcyc : (P * Q).trace = (Vᴴ * P * (Vᴴ)ᴴ).trace := by
      dsimp only [Q]
      rw [← Matrix.mul_assoc P V Vᴴ, Matrix.trace_mul_cycle P V Vᴴ, Matrix.conjTranspose_conjTranspose]
    have hle := loewnerLE_trace_re
      (loewnerLE_conjTranspose_mul_mul (posSemidef_le_trace_smul_one hP) Vᴴ)
    rw [← hcyc] at hle
    have hRHS : (Vᴴ * ((P.trace.re : ℂ) • (1 : Matrix idx₂ idx₂ ℂ)) * (Vᴴ)ᴴ).trace.re =
        P.trace.re * (Vᴴ * V).trace.re := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hRHS, ← hnorm_eq] at hle
    exact hle
  have h1 := hPQ_le hP_pos
  have h2 := hPQ_le hP_neg
  rw [hquad_eq, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  calc |(P_pos * M).trace.re - (P_neg * M).trace.re|
      ≤ |(P_pos * M).trace.re| + |(P_neg * M).trace.re| := abs_sub _ _
    _ ≤ c_L * (P_pos * Q).trace.re + c_L * (P_neg * Q).trace.re := add_le_add hpos_bd hneg_bd
    _ ≤ c_L * (P_pos.trace.re * (star v ⬝ᵥ v).re) +
        c_L * (P_neg.trace.re * (star v ⬝ᵥ v).re) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hc_L) (mul_le_mul_of_nonneg_left h2 hc_L)
    _ = c_L * (P_pos.trace.re + P_neg.trace.re) * (star v ⬝ᵥ v).re := by ring

/-- **Ready-to-Use PSD-Difference Corollary of Zero-Error Positive-Floor Channel Correction**:
If `((c₀ : ℂ) • 1) ≤ choiMatrix Λ.apply` (`c₀ > 0`), `-c_L • 1 ≤ L_a ≤ c_L • 1` (`c_L ≥ 0`),
`Tr(L_a ρ_b) = δ_{a, b}`, and `C_tar - Λ(ρ₀) = P₀_pos - P₀_neg`,
`D_tar - Λ(ρ₁) = P₁_pos - P₁_neg` with `P_{a,±}.PosSemidef`, `Tr(P_{a,+}) = Tr(P_{a,-})`, and
`c_L * (Tr(P₀_+) + Tr(P₀_-) + Tr(P₁_+) + Tr(P₁_-)) ≤ c₀`, then the corrected map is a genuine
`CPTPMap` sending `ρ₀ ↦ C_tar` and `ρ₁ ↦ D_tar` with zero error. -/
theorem choi_positive_floor_two_state_correction_of_psd_diff {idx₁ idx₂ : Type*}
    [Fintype idx₁] [DecidableEq idx₁] [Fintype idx₂] [DecidableEq idx₂]
    (Λ : CPTPMap idx₁ idx₂)
    {c₀ c_L : ℝ} (hc₀ : 0 < c₀) (hc_L : 0 ≤ c_L)
    (hfloor : LoewnerLE ((c₀ : ℂ) • (1 : Matrix (idx₁ × idx₂) (idx₁ × idx₂) ℂ))
      (choiMatrix Λ.apply))
    {ρ₀ ρ₁ : Matrix idx₁ idx₁ ℂ}
    {C_tar D_tar : Matrix idx₂ idx₂ ℂ}
    {L₀ L₁ : Matrix idx₁ idx₁ ℂ}
    (hL₀_herm : L₀.IsHermitian) (hL₁_herm : L₁.IsHermitian)
    (hL₀_lo : LoewnerLE (-(c_L : ℂ) • 1) L₀) (hL₀_hi : LoewnerLE L₀ ((c_L : ℂ) • 1))
    (hL₁_lo : LoewnerLE (-(c_L : ℂ) • 1) L₁) (hL₁_hi : LoewnerLE L₁ ((c_L : ℂ) • 1))
    (hL00 : (L₀ * ρ₀).trace = 1) (hL01 : (L₀ * ρ₁).trace = 0)
    (hL10 : (L₁ * ρ₀).trace = 0) (hL11 : (L₁ * ρ₁).trace = 1)
    {P₀_pos P₀_neg P₁_pos P₁_neg : Matrix idx₂ idx₂ ℂ}
    (hP₀_pos : P₀_pos.PosSemidef) (hP₀_neg : P₀_neg.PosSemidef)
    (hP₁_pos : P₁_pos.PosSemidef) (hP₁_neg : P₁_neg.PosSemidef)
    (hΔ₀_eq : C_tar - Λ.apply ρ₀ = P₀_pos - P₀_neg)
    (hΔ₁_eq : D_tar - Λ.apply ρ₁ = P₁_pos - P₁_neg)
    (hP₀_tr : P₀_pos.trace = P₀_neg.trace)
    (hP₁_tr : P₁_pos.trace = P₁_neg.trace)
    (hdom : c_L * (P₀_pos.trace.re + P₀_neg.trace.re +
        P₁_pos.trace.re + P₁_neg.trace.re) ≤ c₀) :
    ∃ Λ_tilde : CPTPMap idx₁ idx₂,
      (∀ H : Matrix idx₁ idx₁ ℂ,
        Λ_tilde.apply H = Λ.apply H + (L₀ * H).trace • (C_tar - Λ.apply ρ₀) +
          (L₁ * H).trace • (D_tar - Λ.apply ρ₁)) ∧
      Λ_tilde.apply ρ₀ = C_tar ∧
      Λ_tilde.apply ρ₁ = D_tar := by
  have hΔ₀_herm : (C_tar - Λ.apply ρ₀).IsHermitian := by
    rw [hΔ₀_eq]; exact hP₀_pos.isHermitian.sub hP₀_neg.isHermitian
  have hΔ₁_herm : (D_tar - Λ.apply ρ₁).IsHermitian := by
    rw [hΔ₁_eq]; exact hP₁_pos.isHermitian.sub hP₁_neg.isHermitian
  have hΔ₀_tr : (C_tar - Λ.apply ρ₀).trace = 0 := by
    rw [hΔ₀_eq, Matrix.trace_sub, hP₀_tr, sub_self]
  have hΔ₁_tr : (D_tar - Λ.apply ρ₁).trace = 0 := by
    rw [hΔ₁_eq, Matrix.trace_sub, hP₁_tr, sub_self]
  refine choi_positive_floor_two_state_correction Λ hc₀ hfloor hL₀_herm hL₁_herm
    hL00 hL01 hL10 hL11 hΔ₀_herm hΔ₁_herm hΔ₀_tr hΔ₁_tr ?_
  intro v
  have hJ_split : choiMatrix
      (twoStateCorrectionLinearMap L₀ L₁ (C_tar - Λ.apply ρ₀) (D_tar - Λ.apply ρ₁)) =
      choiMatrix (fun H => (L₀ * H).trace • (P₀_pos - P₀_neg)) +
      choiMatrix (fun H => (L₁ * H).trace • (P₁_pos - P₁_neg)) := by
    rw [← hΔ₀_eq, ← hΔ₁_eq]
    exact choiMatrix_add _ _
  rw [hJ_split, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hb0 := choi_rankOne_psd_diff_quad_le hc_L hL₀_lo hL₀_hi hP₀_pos hP₀_neg v
  have hb1 := choi_rankOne_psd_diff_quad_le hc_L hL₁_lo hL₁_hi hP₁_pos hP₁_neg v
  have hvv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
    rw [star_dotProduct_self_eq_sum_norm_sq, Complex.ofReal_re]
    exact Finset.sum_nonneg fun p _ => sq_nonneg _
  calc |(star v ⬝ᵥ (choiMatrix (fun H => (L₀ * H).trace • (P₀_pos - P₀_neg)) *ᵥ v)).re +
          (star v ⬝ᵥ (choiMatrix (fun H => (L₁ * H).trace • (P₁_pos - P₁_neg)) *ᵥ v)).re|
      ≤ |(star v ⬝ᵥ (choiMatrix (fun H => (L₀ * H).trace • (P₀_pos - P₀_neg)) *ᵥ v)).re| +
          |(star v ⬝ᵥ (choiMatrix (fun H => (L₁ * H).trace • (P₁_pos - P₁_neg)) *ᵥ v)).re| :=
        abs_add_le _ _
    _ ≤ c_L * (P₀_pos.trace.re + P₀_neg.trace.re) * (star v ⬝ᵥ v).re +
          c_L * (P₁_pos.trace.re + P₁_neg.trace.re) * (star v ⬝ᵥ v).re :=
        add_le_add hb0 hb1
    _ = (c_L * (P₀_pos.trace.re + P₀_neg.trace.re +
          P₁_pos.trace.re + P₁_neg.trace.re)) * (star v ⬝ᵥ v).re := by ring
    _ ≤ c₀ * (star v ⬝ᵥ v).re := mul_le_mul_of_nonneg_right hdom hvv_nn

end BlockDiagMemory
