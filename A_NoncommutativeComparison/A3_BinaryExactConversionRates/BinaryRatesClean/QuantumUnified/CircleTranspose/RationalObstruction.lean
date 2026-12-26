module

public import QuantumUnified.Basic
public import QuantumUnified.MultiCatalysis.TripleActivation
public import QuantumUnified.CircleTranspose.ToeplitzSchur

/-!
# Concrete 3D Gaussian-Rational Transpose Obstruction & Asymptotic Rate Bound (`Section 13/C/03`)

Instantiates the directed circle Block-Toeplitz Schur-complement framework on the canonical 3D
faithful Gaussian-rational quantum statistical experiment `Z = (P/B, Q/B)` (`Section 13/C/03 §1`):
1. **3D Faithful Gaussian-Rational Prototype & Symmetric Invariance**:
   `P = diag(16, 1, 1/16)`, `U = I + ((i - 1)/3) J₃`, `Q = U P Uᴴ`, `B = Tr P = 273/16`.
   Proves `IsFaithfulExperiment q13GaussianExp`, `PTPConvertible q13GaussianExp (expTranspose q13GaussianExp)`,
   exact equality of the half-order Petz affinity `Tr(Z_0^{1/2} Z_1^{1/2}) = Tr((Z_0ᵀ)^{1/2} (Z_1ᵀ)^{1/2}) = 9/13`,
   and non-vanishing chiral cubic commutator `Tr([P, Q]³) = (365765625 / 16384) i ≠ 0`;
2. **Unconditional Single-Copy Physical `CPTPMap` Obstruction (`Z ↮ Zᵀ`)**:
   Via exact Gaussian-rational primal and dual `L D Lᴴ` certificates for `directedCircleDualMonotone`,
   proves unconditionally:
   `directedCircleDualMonotone (expTranspose q13GaussianExp) ≤ 7336887 / 7340032 < 1 < 527989 / 524288 ≤ directedCircleDualMonotone q13GaussianExp`,
   hence **`¬ ExactConvertible q13GaussianExp (expTranspose q13GaussianExp)`** AND
   **`¬ ExactConvertible (expTranspose q13GaussianExp) q13GaussianExp`** — strictly separating
   physical `CPTPMap` channels from Positive Trace-Preserving maps (`PTPMap`);
3. **Multi-Copy Tensor-Power & Asymptotic Rate Bound (`4498132^1000 > 4414270^977 * 10^161`)**:
   Proves the exact integer certificate `4414270 ^ 977 * 10 ^ 161 < 4498132 ^ 1000`, the resulting
   logarithmic rate bound `log G(Z) / log G(Zᵀ) < 977 / 1000 < 1`, and universal multi-copy /
   catalytic tensor-power conversion impossibility for `(m : ℝ) / (n : ℝ) ≥ 977 / 1000`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumUnified.CircleTranspose

open Matrix BigOperators QuantumUnified QuantumUnified.MultiCatalysis
open scoped ComplexConjugate

/-! ## 1. The 3D Gaussian-Rational Quantum Statistical Experiment (`Section 13/C/03 §1`) -/

/-- Unnormalized diagonal matrix `P = diag(16, 1, 1/16)`. -/
def q13RawP : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(16 : ℂ), (1 : ℂ), (1 / 16 : ℂ)]

/-- Exact rational square root `P^{1/2} = diag(4, 1, 1/4)`. -/
def q13RawPHalf : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(4 : ℂ), (1 : ℂ), (1 / 4 : ℂ)]

/-- All-ones `3 × 3` matrix `J₃ = e eᴴ`. -/
def q13Ones : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun _ _ => 1

/-- Symmetric Gaussian-rational unitary `U = I + ((i - 1)/3) J₃`. -/
def q13Unitary : Matrix (Fin 3) (Fin 3) ℂ :=
  1 + ((Complex.I - 1) / 3 : ℂ) • q13Ones

theorem q13Unitary_spec :
    q13Unitary * q13Unitaryᴴ = 1 ∧
    q13Unitaryᴴ * q13Unitary = 1 ∧
    q13Unitaryᵀ = q13Unitary := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [q13Unitary, q13Ones, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      rw [Complex.ext_iff]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [q13Unitary, q13Ones, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      rw [Complex.ext_iff]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [q13Unitary, q13Ones, transpose_apply]

/-- Unnormalized rotated matrix `Q = U P Uᴴ`. -/
def q13RawQ : Matrix (Fin 3) (Fin 3) ℂ :=
  q13Unitary * q13RawP * q13Unitaryᴴ

/-- Normalized states `Z_0 = P / B` and `Z_1 = Q / B` with `B = 273 / 16`. -/
def q13StateZ0 : Matrix (Fin 3) (Fin 3) ℂ :=
  ((16 / 273 : ℝ) : ℂ) • q13RawP

def q13StateZ1 : Matrix (Fin 3) (Fin 3) ℂ :=
  ((16 / 273 : ℝ) : ℂ) • q13RawQ

/-- The 3D Gaussian-rational binary quantum experiment `Z = (P / B, Q / B)` (`Section 13/C/03`). -/
def q13GaussianExp : Experiment 2 3 :=
  ![q13StateZ0, q13StateZ1]

lemma q13RawP_isPD : IsPD q13RawP := by
  have heq : q13RawP = Matrix.diagonal (fun i : Fin 3 => ((![16, 1, (1 / 16 : ℝ)] : Fin 3 → ℝ) i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q13RawP]
  rw [heq]
  exact isPD_diagonal_ofReal (fun i => by fin_cases i <;> norm_num)

lemma q13RawQ_isPD : IsPD q13RawQ := by
  have hP := q13RawP_isPD
  refine ⟨?_, fun v hv => ?_⟩
  · unfold q13RawQ
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hP.1.eq, Matrix.mul_assoc]
  · unfold q13RawQ
    rw [vecQuad_conj]
    apply hP.2 (q13Unitaryᴴ *ᵥ v)
    intro hzero
    apply hv
    have hmul := congrArg (fun w => q13Unitary *ᵥ w) hzero
    rw [mulVec_mulVec, q13Unitary_spec.1, one_mulVec, mulVec_zero] at hmul
    exact hmul

theorem q13GaussianExp_isFaithful : IsFaithfulExperiment q13GaussianExp := by
  intro i
  fin_cases i
  · change IsFaithfulState q13StateZ0
    refine ⟨⟨?_, fun v hv => ?_⟩, ?_⟩
    · unfold q13StateZ0
      rw [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, q13RawP_isPD.1.eq]
    · unfold q13StateZ0
      rw [vecQuad_smul_real]
      exact mul_pos (by norm_num) (q13RawP_isPD.2 v hv)
    · simp only [q13StateZ0, q13RawP, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
        Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, smul_eq_mul]
      norm_num
  · change IsFaithfulState q13StateZ1
    refine ⟨⟨?_, fun v hv => ?_⟩, ?_⟩
    · unfold q13StateZ1
      rw [IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, q13RawQ_isPD.1.eq]
    · unfold q13StateZ1
      rw [vecQuad_smul_real]
      exact mul_pos (by norm_num) (q13RawQ_isPD.2 v hv)
    · have htrQ : Matrix.trace q13RawQ = Matrix.trace q13RawP := by
        unfold q13RawQ
        rw [Matrix.trace_mul_cycle, q13Unitary_spec.2.1, Matrix.one_mul]
      unfold q13StateZ1
      rw [trace_smul, htrQ]
      simp only [q13RawP, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, smul_eq_mul]
      norm_num

/-! ## 2. PTP Convertibility, Exact Half-Order Petz Affinity `9/13`, and Chiral Commutator -/

/-- Exact positive square roots `Z_0^{1/2}` and `Z_1^{1/2}`. -/
def q13Z0Sqrt : Matrix (Fin 3) (Fin 3) ℂ :=
  ((4 / Real.sqrt 273 : ℝ) : ℂ) • q13RawPHalf

def q13Z1Sqrt : Matrix (Fin 3) (Fin 3) ℂ :=
  ((4 / Real.sqrt 273 : ℝ) : ℂ) • (q13Unitary * q13RawPHalf * q13Unitaryᴴ)

/-- **Exact Half-Order Petz Affinity Invariance (`Section 13/C/03 §1`)**:
    `q13Z0Sqrt` and `q13Z1Sqrt` are exact positive semidefinite matrix square roots of `Z_0, Z_1`
    (and their transposes are exact PSD square roots of `Z_0ᵀ, Z_1ᵀ`), with identical Petz
    half-order affinity `Tr(Z_0^{1/2} Z_1^{1/2}) = Tr((Z_0ᵀ)^{1/2} (Z_1ᵀ)^{1/2}) = 9 / 13`! -/
theorem q13_petz_half_affinity_eq_9_div_13 :
    IsPSD q13Z0Sqrt ∧ q13Z0Sqrt * q13Z0Sqrt = q13StateZ0 ∧
    IsPSD q13Z1Sqrt ∧ q13Z1Sqrt * q13Z1Sqrt = q13StateZ1 ∧
    IsPSD (q13Z0Sqrt)ᵀ ∧ (q13Z0Sqrt)ᵀ * (q13Z0Sqrt)ᵀ = expTranspose q13GaussianExp 0 ∧
    IsPSD (q13Z1Sqrt)ᵀ ∧ (q13Z1Sqrt)ᵀ * (q13Z1Sqrt)ᵀ = expTranspose q13GaussianExp 1 ∧
    Matrix.trace (q13Z0Sqrt * q13Z1Sqrt) = (9 / 13 : ℂ) ∧
    Matrix.trace ((q13Z0Sqrt)ᵀ * (q13Z1Sqrt)ᵀ) = (9 / 13 : ℂ) := by
  have hPh_psd : IsPSD q13RawPHalf := by
    have heq : q13RawPHalf = Matrix.diagonal (fun i : Fin 3 => ((![4, 1, (1 / 4 : ℝ)] : Fin 3 → ℝ) i : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [q13RawPHalf]
    rw [heq]
    exact isPSD_diagonal_ofReal (fun i => by fin_cases i <;> norm_num)
  have hPh_sq : q13RawPHalf * q13RawPHalf = q13RawP := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [q13RawPHalf, q13RawP, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hc_nn : 0 ≤ (4 / Real.sqrt 273 : ℝ) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hc_sq : ((4 / Real.sqrt 273 : ℝ) : ℂ) * ((4 / Real.sqrt 273 : ℝ) : ℂ) =
      ((16 / 273 : ℝ) : ℂ) := by
    have hr : (4 / Real.sqrt 273 : ℝ) * (4 / Real.sqrt 273 : ℝ) = 16 / 273 := by
      calc
        (4 / Real.sqrt 273 : ℝ) * (4 / Real.sqrt 273) = 16 / (Real.sqrt 273 ^ 2) := by ring
        _ = 16 / 273 := by rw [Real.sq_sqrt (by norm_num)]
    exact_mod_cast hr
  have h0_psd : IsPSD q13Z0Sqrt := hPh_psd.smul_real hc_nn
  have h1_psd : IsPSD q13Z1Sqrt := (hPh_psd.conj q13Unitary).smul_real hc_nn
  have h0_sq : q13Z0Sqrt * q13Z0Sqrt = q13StateZ0 := by
    unfold q13Z0Sqrt q13StateZ0
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq, hPh_sq]
  have h1_sq : q13Z1Sqrt * q13Z1Sqrt = q13StateZ1 := by
    unfold q13Z1Sqrt q13StateZ1 q13RawQ
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq]
    congr 1
    calc
      (q13Unitary * q13RawPHalf * q13Unitaryᴴ) * (q13Unitary * q13RawPHalf * q13Unitaryᴴ)
          = q13Unitary * (q13RawPHalf * ((q13Unitaryᴴ * q13Unitary) * (q13RawPHalf * q13Unitaryᴴ))) := by
            simp only [Matrix.mul_assoc]
      _ = q13Unitary * ((q13RawPHalf * q13RawPHalf) * q13Unitaryᴴ) := by
            rw [q13Unitary_spec.2.1, Matrix.one_mul, Matrix.mul_assoc]
      _ = q13Unitary * q13RawP * q13Unitaryᴴ := by
            rw [hPh_sq, Matrix.mul_assoc]
  have h0T_sq : (q13Z0Sqrt)ᵀ * (q13Z0Sqrt)ᵀ = expTranspose q13GaussianExp 0 := by
    change (q13Z0Sqrt)ᵀ * (q13Z0Sqrt)ᵀ = (q13StateZ0)ᵀ
    rw [← transpose_mul, h0_sq]
  have h1T_sq : (q13Z1Sqrt)ᵀ * (q13Z1Sqrt)ᵀ = expTranspose q13GaussianExp 1 := by
    change (q13Z1Sqrt)ᵀ * (q13Z1Sqrt)ᵀ = (q13StateZ1)ᵀ
    rw [← transpose_mul, h1_sq]
  have htr_raw : Matrix.trace (q13RawPHalf * (q13Unitary * q13RawPHalf * q13Unitaryᴴ)) =
      (189 / 16 : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three,
      q13RawPHalf, q13Unitary, q13Ones, conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul]
    rw [Complex.ext_iff]; norm_num
  have htr01 : Matrix.trace (q13Z0Sqrt * q13Z1Sqrt) = (9 / 13 : ℂ) := by
    unfold q13Z0Sqrt q13Z1Sqrt
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq, trace_smul, htr_raw, smul_eq_mul]
    norm_num
  have htr01T : Matrix.trace ((q13Z0Sqrt)ᵀ * (q13Z1Sqrt)ᵀ) = (9 / 13 : ℂ) := by
    rw [← transpose_mul, trace_transpose, Matrix.trace_mul_comm, htr01]
  exact ⟨h0_psd, h0_sq, h1_psd, h1_sq, h0_psd.transpose, h0T_sq, h1_psd.transpose, h1T_sq,
    htr01, htr01T⟩

/-- **Chiral Cubic Commutator Non-Vanishing & Sign Reversal**:
    `Tr([P, Q]³) = (365765625 / 16384) i ≠ 0`, so
    `Tr([Z_0ᵀ, Z_1ᵀ]³) = -Tr([Z_0, Z_1]³) ≠ Tr([Z_0, Z_1]³)`! -/
theorem q13_chiral_commutator_cube :
    Matrix.trace ((q13RawP * q13RawQ - q13RawQ * q13RawP) ^ 3) =
      (365765625 / 16384 : ℂ) * Complex.I ∧
    Matrix.trace ((q13StateZ0 * q13StateZ1 - q13StateZ1 * q13StateZ0) ^ 3) ≠ 0 ∧
    Matrix.trace (((expTranspose q13GaussianExp 0) * (expTranspose q13GaussianExp 1) -
      (expTranspose q13GaussianExp 1) * (expTranspose q13GaussianExp 0)) ^ 3) =
      -Matrix.trace ((q13StateZ0 * q13StateZ1 - q13StateZ1 * q13StateZ0) ^ 3) := by
  have hraw : Matrix.trace ((q13RawP * q13RawQ - q13RawQ * q13RawP) ^ 3) =
      (365765625 / 16384 : ℂ) * Complex.I := by
    rw [pow_succ, pow_two]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_three,
      q13RawP, q13RawQ, q13Unitary, q13Ones, conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul]
    rw [Complex.ext_iff]; norm_num
  have hZ_ne : Matrix.trace ((q13StateZ0 * q13StateZ1 - q13StateZ1 * q13StateZ0) ^ 3) ≠ 0 := by
    have hscale : q13StateZ0 * q13StateZ1 - q13StateZ1 * q13StateZ0 =
        (((16 / 273 : ℝ) ^ 2 : ℝ) : ℂ) • (q13RawP * q13RawQ - q13RawQ * q13RawP) := by
      unfold q13StateZ0 q13StateZ1
      ext i j
      simp only [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hscale, smul_pow, trace_smul, hraw, smul_eq_mul]
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      Complex.zero_im] at him
    norm_num at him
  exact ⟨hraw, hZ_ne, trace_commutator_cube_transpose q13StateZ0 q13StateZ1⟩

/-! ## 3. Exact Rational Primal-Dual Certificates & Unconditional `CPTPMap` Obstruction -/

/-- Universal helper: any matrix admitting an exact rational `L * diagonal d * Lᴴ` factorization
    with `d ≥ 0` satisfies both `IsSOSMatrix` and `IsPSD`! -/
lemma isSOSMatrix_of_ldl {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (L : Matrix (Fin m) (Fin n) ℂ) (d : Fin n → ℝ)
    (hd : ∀ i : Fin n, 0 ≤ d i)
    (heq : M = L * Matrix.diagonal (fun i => (d i : ℂ)) * Lᴴ) :
    IsSOSMatrix M := by
  let Dsqrt : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (d i) : ℝ) : ℂ))
  have hD_herm : Dsqrtᴴ = Dsqrt := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Dsqrt, conjTranspose_apply]
    · simp [Dsqrt, conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hD_sq : Dsqrt * Dsqrt = Matrix.diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Dsqrt, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        have hr : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd i)
        exact_mod_cast hr
      · intro k _ hk; simp [hk]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp only [Dsqrt, Matrix.mul_apply, Matrix.diagonal_apply_ne _ hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [Matrix.diagonal_apply_ne _ hij]
      · simp [Matrix.diagonal_apply_ne _ hik]
  have hfac : M = (L * Dsqrt) * (L * Dsqrt)ᴴ := by
    rw [conjTranspose_mul, hD_herm, Matrix.mul_assoc, ← Matrix.mul_assoc Dsqrt Dsqrt,
      hD_sq, ← Matrix.mul_assoc, ← heq]
  rw [hfac]
  exact isSOSMatrix_mul_conjTranspose (L * Dsqrt)

lemma mul_diagonal_mul_conjTranspose_apply {m n : ℕ}
    (L : Matrix (Fin m) (Fin n) ℂ) (d : Fin n → ℝ) (p q : Fin m) :
    (L * Matrix.diagonal (fun i => (d i : ℂ)) * Lᴴ) p q =
      ∑ k : Fin n, L p k * (d k : ℂ) * star (L q k) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hjk; rw [Matrix.diagonal_apply_ne _ hjk, mul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

lemma sum_fin_three {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    (∑ i : Fin 3, f i) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [Fin.sum_univ_three]; rfl

lemma sum_fin_four {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    (∑ i : Fin 4, f i) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  rw [Fin.sum_univ_four]; rfl

lemma sum_fin_six {α : Type*} [AddCommMonoid α] (f : Fin 6 → α) :
    (∑ i : Fin 6, f i) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
      f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ := by
  rw [Fin.sum_univ_six]; rfl

lemma block2x2_apply {d : ℕ} (M00 M01 M10 M11 : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin 2) (r c : Fin d) :
    block2x2 M00 M01 M10 M11 (finProdFinEquiv (a, r)) (finProdFinEquiv (b, c)) =
      match a.val, b.val with
      | 0, 0 => M00 r c
      | 0, 1 => M01 r c
      | 1, 0 => M10 r c
      | _, _ => M11 r c := by
  unfold block2x2 matrixUnit
  simp only [Matrix.add_apply, matTensor_apply, Equiv.symm_apply_apply, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;> simp

/-! ### 3A. Primal Certificate Proving `directedCircleDualMonotone (expTranspose q13GaussianExp) < 1` -/

def primalLA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (-287 / 2048 : ℂ) - (369 / 1024 : ℂ) * Complex.I
    | 0, 1 => (-271 / 512 : ℂ) - (109 / 2048 : ℂ) * Complex.I
    | 0, 2 => (11 / 512 : ℂ) + (175 / 1024 : ℂ) * Complex.I
    | 1, 0 => (-673 / 1024 : ℂ) - (543 / 2048 : ℂ) * Complex.I
    | 1, 1 => (969 / 2048 : ℂ) + (105 / 2048 : ℂ) * Complex.I
    | 1, 2 => (5 / 2048 : ℂ) - (537 / 2048 : ℂ) * Complex.I
    | 2, 0 => (-191 / 256 : ℂ) + (425 / 2048 : ℂ) * Complex.I
    | 2, 1 => (-271 / 1024 : ℂ) - (481 / 1024 : ℂ) * Complex.I
    | 2, 2 => (2685 / 2048 : ℂ) - (1703 / 1024 : ℂ) * Complex.I
    | _, _ => 0

def primalLB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (963 / 2048 : ℂ) + (791 / 2048 : ℂ) * Complex.I
    | 0, 1 => (-7 / 32 : ℂ) + (701 / 2048 : ℂ) * Complex.I
    | 0, 2 => (2691 / 2048 : ℂ) - (71 / 256 : ℂ) * Complex.I
    | 1, 0 => (145 / 512 : ℂ) + (1633 / 2048 : ℂ) * Complex.I
    | 1, 1 => (241 / 512 : ℂ) - (143 / 512 : ℂ) * Complex.I
    | 1, 2 => (381 / 512 : ℂ) + (45 / 2048 : ℂ) * Complex.I
    | 2, 0 => (-2275 / 2048 : ℂ) + (1363 / 2048 : ℂ) * Complex.I
    | 2, 1 => (-641 / 1024 : ℂ) + (411 / 2048 : ℂ) * Complex.I
    | 2, 2 => (-273 / 2048 : ℂ) + (785 / 1024 : ℂ) * Complex.I
    | _, _ => 0

def primalA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (969193 / 2097152 : ℂ)
    | 0, 1 => (-462535 / 4194304 : ℂ) + (217771 / 1048576 : ℂ) * Complex.I
    | 0, 2 => (-16043 / 262144 : ℂ) + (1355523 / 4194304 : ℂ) * Complex.I
    | 1, 0 => (-462535 / 4194304 : ℂ) - (217771 / 1048576 : ℂ) * Complex.I
    | 1, 1 => (3344945 / 4194304 : ℂ)
    | 1, 2 => (380269 / 524288 : ℂ) + (852207 / 4194304 : ℂ) * Complex.I
    | 2, 0 => (-16043 / 262144 : ℂ) - (1355523 / 4194304 : ℂ) * Complex.I
    | 2, 1 => (380269 / 524288 : ℂ) - (852207 / 4194304 : ℂ) * Complex.I
    | 2, 2 => (11272339 / 2097152 : ℂ)
    | _, _ => 0

def primalB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (2452315 / 1048576 : ℂ)
    | 0, 1 => (5092923 / 4194304 : ℂ) - (840509 / 2097152 : ℂ) * Complex.I
    | 0, 2 => (-234581 / 524288 : ℂ) - (3948227 / 2097152 : ℂ) * Complex.I
    | 1, 0 => (5092923 / 4194304 : ℂ) + (840509 / 2097152 : ℂ) * Complex.I
    | 1, 1 => (3292085 / 2097152 : ℂ)
    | 1, 2 => (-910063 / 4194304 : ℂ) - (821685 / 524288 : ℂ) * Complex.I
    | 2, 0 => (-234581 / 524288 : ℂ) + (3948227 / 2097152 : ℂ) * Complex.I
    | 2, 1 => (-910063 / 4194304 : ℂ) + (821685 / 524288 : ℂ) * Complex.I
    | 2, 2 => (2846317 / 1048576 : ℂ)
    | _, _ => 0

def primalUA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (4851 / 16384 : ℂ)
    | 0, 1 => (-767 / 16384 : ℂ) + (285 / 4096 : ℂ) * Complex.I
    | 0, 2 => (13 / 16384 : ℂ) + (479 / 16384 : ℂ) * Complex.I
    | 1, 0 => (-767 / 16384 : ℂ) - (285 / 4096 : ℂ) * Complex.I
    | 1, 1 => (6629 / 16384 : ℂ)
    | 1, 2 => (1045 / 16384 : ℂ) + (339 / 16384 : ℂ) * Complex.I
    | 2, 0 => (13 / 16384 : ℂ) - (479 / 16384 : ℂ) * Complex.I
    | 2, 1 => (1045 / 16384 : ℂ) - (339 / 16384 : ℂ) * Complex.I
    | 2, 2 => (6829 / 8192 : ℂ)
    | _, _ => 0

def primalUB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (8915 / 16384 : ℂ)
    | 0, 1 => (1551 / 16384 : ℂ) - (317 / 4096 : ℂ) * Complex.I
    | 0, 2 => (-137 / 8192 : ℂ) - (801 / 4096 : ℂ) * Complex.I
    | 1, 0 => (1551 / 16384 : ℂ) + (317 / 4096 : ℂ) * Complex.I
    | 1, 1 => (7203 / 16384 : ℂ)
    | 1, 2 => (-31 / 512 : ℂ) - (1467 / 8192 : ℂ) * Complex.I
    | 2, 0 => (-137 / 8192 : ℂ) + (801 / 4096 : ℂ) * Complex.I
    | 2, 1 => (-31 / 512 : ℂ) + (1467 / 8192 : ℂ) * Complex.I
    | 2, 2 => (4509 / 8192 : ℂ)
    | _, _ => 0

def primalL_L1 : Matrix (Fin (2 * 3)) (Fin 6) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (1 : ℂ)
    | 1, 0 => (-266183 / 696530 : ℂ) - (289622 / 348265 : ℂ) * Complex.I
    | 1, 1 => (1 : ℂ)
    | 2, 0 => (-130008 / 348265 : ℂ) - (1232899 / 696530 : ℂ) * Complex.I
    | 2, 1 => (1149253239676 / 741449413105 : ℂ) - (710704128803 / 741449413105 : ℂ) * Complex.I
    | 2, 2 => (1 : ℂ)
    | 3, 0 => (-620928 / 348265 : ℂ)
    | 3, 1 => (-193795897088 / 741449413105 : ℂ) + (516062321664 / 741449413105 : ℂ) * Complex.I
    | 3, 2 => (166709091317423360 / 3270621116610949847 : ℂ) + (295051996713781248 / 3270621116610949847 : ℂ) * Complex.I
    | 3, 3 => (1 : ℂ)
    | 4, 0 => (98176 / 348265 : ℂ) + (29184 / 69653 : ℂ) * Complex.I
    | 4, 1 => (-960715993344 / 741449413105 : ℂ) - (36052871168 / 741449413105 : ℂ) * Complex.I
    | 4, 2 => (595791205749797120 / 3270621116610949847 : ℂ) + (266163019592443904 / 3270621116610949847 : ℂ) * Complex.I
    | 4, 3 => (24522625512429289513 / 100103539036987007467 : ℂ) + (15410726794307596652 / 100103539036987007467 : ℂ) * Complex.I
    | 4, 4 => (1 : ℂ)
    | 5, 0 => (-1664 / 348265 : ℂ) + (61312 / 348265 : ℂ) * Complex.I
    | 5, 1 => (-116192346368 / 741449413105 : ℂ) + (95015807744 / 741449413105 : ℂ) * Complex.I
    | 5, 2 => (-2143764445947012352 / 9811863349832849541 : ℂ) + (30585125212416 / 3270621116610949847 : ℂ) * Complex.I
    | 5, 3 => (-5683785667219272427 / 100103539036987007467 : ℂ) - (506338994955169207 / 100103539036987007467 : ℂ) * Complex.I
    | 5, 4 => (-43983634882825888225 / 164257638332373653931 : ℂ) + (20260574210763209173 / 164257638332373653931 : ℂ) * Complex.I
    | 5, 5 => (1 : ℂ)
    | _, _ => 0

def primald_L1 (i : Fin 6) : ℝ := match i.val with
  | 0 => (348265 / 2097152 : ℝ)
  | 1 => (148289882621 / 584291713024 : ℝ)
  | 2 => (9811863349832849541 / 3109864239183953920 : ℝ)
  | 3 => (100103539036987007467 / 53585856374553802293248 : ℝ)
  | 4 => (492772914997120961793 / 820048191790997565169664 : ℝ)
  | 5 => (17909397801395777539 / 112133214434900414416896 : ℝ)
  | _ => 0

def primalL_L2 : Matrix (Fin (2 * 3)) (Fin 6) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (1 : ℂ)
    | 1, 0 => (4695867 / 7527020 : ℂ) + (135641 / 752702 : ℂ) * Complex.I
    | 1, 1 => (1 : ℂ)
    | 2, 0 => (-451626 / 1881755 : ℂ) + (707623 / 752702 : ℂ) * Complex.I
    | 2, 1 => (-6053727234552 / 11788580288251 : ℂ) + (8145745567470 / 11788580288251 : ℂ) * Complex.I
    | 2, 2 => (1 : ℂ)
    | 3, 0 => (-114112 / 376351 : ℂ)
    | 3, 1 => (7728447048960 / 11788580288251 : ℂ) - (652322250240 / 11788580288251 : ℂ) * Complex.I
    | 3, 2 => (80715786995593552 / 611429946386141849 : ℂ) - (486544531119707200 / 611429946386141849 : ℂ) * Complex.I
    | 3, 3 => (1 : ℂ)
    | 4, 0 => (-99264 / 1881755 : ℂ) - (81152 / 1881755 : ℂ) * Complex.I
    | 4, 1 => (-11574760310528 / 11788580288251 : ℂ) + (985745266176 / 11788580288251 : ℂ) * Complex.I
    | 4, 2 => (-306757784562374736 / 611429946386141849 : ℂ) - (512360688141520032 / 611429946386141849 : ℂ) * Complex.I
    | 4, 3 => (-1104718550422384071 / 5265073018789716277 : ℂ) - (1643559768340091060 / 5265073018789716277 : ℂ) * Complex.I
    | 4, 4 => (1 : ℂ)
    | 5, 0 => (17536 / 1881755 : ℂ) - (205056 / 1881755 : ℂ) * Complex.I
    | 5, 1 => (207282686464 / 906813868327 : ℂ) - (1706767992832 / 11788580288251 : ℂ) * Complex.I
    | 5, 2 => (-869516519866765248 / 611429946386141849 : ℂ) + (12982227708800 / 611429946386141849 : ℂ) * Complex.I
    | 5, 3 => (-68515089866098686 / 5265073018789716277 : ℂ) - (2332784057271715940 / 5265073018789716277 : ℂ) * Complex.I
    | 5, 4 => (3746077435083312263 / 27274177986676382996 : ℂ) - (13962296832391874713 / 27274177986676382996 : ℂ) * Complex.I
    | 5, 5 => (1 : ℂ)
    | _, _ => 0

def primald_L2 (i : Fin 6) : ℝ := match i.val with
  | 0 => (1881755 / 1048576 : ℝ)
  | 1 => (11788580288251 / 31570610094080 : ℝ)
  | 2 => (611429946386141849 / 3090305591083270144 : ℝ)
  | 3 => (5265073018789716277 / 10017668241590548054016 : ℝ)
  | 4 => (6818544496669095749 / 10782869542481338935296 : ℝ)
  | 5 => (40741727682110734013 / 111715033033426464751616 : ℝ)
  | _ => 0

def primalL_MT : Matrix (Fin (2 * 3)) (Fin 6) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (1 : ℂ)
    | 1, 0 => (805182 / 1147189 : ℂ) + (421351 / 3441567 : ℂ) * Complex.I
    | 1, 1 => (1 : ℂ)
    | 2, 0 => (-366692 / 1147189 : ℂ) + (7238531 / 6883134 : ℂ) * Complex.I
    | 2, 1 => (9649028412130 / 5463520982299 : ℂ) + (3564405295953 / 5463520982299 : ℂ) * Complex.I
    | 2, 2 => (1 : ℂ)
    | 3, 0 => (-57309 / 1147189 : ℂ) + (4283702 / 3441567 : ℂ) * Complex.I
    | 3, 1 => (1052093880869 / 5463520982299 : ℂ) + (1478606733951 / 5463520982299 : ℂ) * Complex.I
    | 3, 2 => (-23026870697710821710 / 190170373899154780953 : ℂ) + (23092734563101972018 / 190170373899154780953 : ℂ) * Complex.I
    | 3, 3 => (1 : ℂ)
    | 4, 0 => (-2832449 / 6883134 : ℂ) + (4093583 / 6883134 : ℂ) * Complex.I
    | 4, 1 => (10282788472480 / 5463520982299 : ℂ) + (5737747137865 / 5463520982299 : ℂ) * Complex.I
    | 4, 2 => (-17683994546517391943 / 190170373899154780953 : ℂ) - (24472403002692574307 / 190170373899154780953 : ℂ) * Complex.I
    | 4, 3 => (-128956538546498068533496604 / 371195594874870341209737901 : ℂ) - (233765546966206051401943245 / 371195594874870341209737901 : ℂ) * Complex.I
    | 4, 4 => (1 : ℂ)
    | 5, 0 => (-4102811 / 3441567 : ℂ) - (4055723 / 6883134 : ℂ) * Complex.I
    | 5, 1 => (9951958302665 / 5463520982299 : ℂ) - (3231294586462 / 5463520982299 : ℂ) * Complex.I
    | 5, 2 => (189954557277497889569 / 190170373899154780953 : ℂ) + (16476357655070521724 / 190170373899154780953 : ℂ) * Complex.I
    | 5, 3 => (385775400154430043933863045 / 371195594874870341209737901 : ℂ) + (7544996141335493903106390 / 371195594874870341209737901 : ℂ) * Complex.I
    | 5, 4 => (-982754514774973189586057726232 / 6988339183054652019830150186743 : ℂ) + (2991488460380012599654889778166 / 6988339183054652019830150186743 : ℂ) * Complex.I
    | 5, 5 => (1 : ℂ)
    | _, _ => 0

def primald_MT (i : Fin 6) : ℝ := match i.val with
  | 0 => (3441567 / 8388608 : ℝ)
  | 1 => (5463520982299 / 57739912937472 : ℝ)
  | 2 => (190170373899154780953 / 183325343281124999168 : ℝ)
  | 3 => (371195594874870341209737901 / 1595264719853440988740583424 : ℝ)
  | 4 => (6988339183054652019830150186743 / 3113814336732096343234737034231808 : ℝ)
  | 5 => (71182244921707599180813645157281 / 60063973337792744232339504608313344 : ℝ)
  | _ => 0

lemma primalLA_mul_eq : primalLA * primalLAᴴ = primalA := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_three]
    dsimp only [conjTranspose_apply, primalLA, primalA, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma primalLB_mul_eq : primalLB * primalLBᴴ = primalB := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_three]
    dsimp only [conjTranspose_apply, primalLB, primalB, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma primal_L1_ldl_row_0 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalA - primalUA) (-primalUA) (-primalUA) (1 - primalUA)) (finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L1 * Matrix.diagonal (fun i => (primald_L1 i : ℂ)) * primalL_L1ᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num

lemma primal_L1_ldl_row_1 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalA - primalUA) (-primalUA) (-primalUA) (1 - primalUA)) (finProdFinEquiv (⟨0, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L1 * Matrix.diagonal (fun i => (primald_L1 i : ℂ)) * primalL_L1ᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num

lemma primal_L1_ldl_row_2 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalA - primalUA) (-primalUA) (-primalUA) (1 - primalUA)) (finProdFinEquiv (⟨0, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L1 * Matrix.diagonal (fun i => (primald_L1 i : ℂ)) * primalL_L1ᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num

lemma primal_L1_ldl_row_3 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalA - primalUA) (-primalUA) (-primalUA) (1 - primalUA)) (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L1 * Matrix.diagonal (fun i => (primald_L1 i : ℂ)) * primalL_L1ᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      simp only [Matrix.one_apply]
      rw [Complex.ext_iff]; norm_num

lemma primal_L1_ldl_row_4 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalA - primalUA) (-primalUA) (-primalUA) (1 - primalUA)) (finProdFinEquiv (⟨1, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L1 * Matrix.diagonal (fun i => (primald_L1 i : ℂ)) * primalL_L1ᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      simp only [Matrix.one_apply]
      rw [Complex.ext_iff]; norm_num

lemma primal_L1_ldl_row_5 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalA - primalUA) (-primalUA) (-primalUA) (1 - primalUA)) (finProdFinEquiv (⟨1, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L1 * Matrix.diagonal (fun i => (primald_L1 i : ℂ)) * primalL_L1ᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalUA, primalL_L1, primald_L1]
      simp only [Matrix.one_apply]
      rw [Complex.ext_iff]; norm_num

lemma primal_L1_ldl_eq : block2x2 (primalA - primalUA) (-primalUA) (-primalUA) (1 - primalUA) = primalL_L1 * Matrix.diagonal (fun i => (primald_L1 i : ℂ)) * primalL_L1ᴴ := by
  ext p q
  obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  fin_cases a <;> fin_cases r
  · exact primal_L1_ldl_row_0 b c
  · exact primal_L1_ldl_row_1 b c
  · exact primal_L1_ldl_row_2 b c
  · exact primal_L1_ldl_row_3 b c
  · exact primal_L1_ldl_row_4 b c
  · exact primal_L1_ldl_row_5 b c

lemma primal_L1_isPSD :
    IsPSD (block2x2 (primalA - primalUA) (-primalUA) (-primalUA) (1 - primalUA)) :=
  (isSOSMatrix_of_ldl _ primalL_L1 primald_L1
    (fun i => by fin_cases i <;> norm_num [primald_L1]) primal_L1_ldl_eq).isPSD

lemma primal_L2_ldl_row_0 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalB - primalUB) (-primalUB) (-primalUB) (1 - primalUB)) (finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L2 * Matrix.diagonal (fun i => (primald_L2 i : ℂ)) * primalL_L2ᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num

lemma primal_L2_ldl_row_1 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalB - primalUB) (-primalUB) (-primalUB) (1 - primalUB)) (finProdFinEquiv (⟨0, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L2 * Matrix.diagonal (fun i => (primald_L2 i : ℂ)) * primalL_L2ᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num

lemma primal_L2_ldl_row_2 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalB - primalUB) (-primalUB) (-primalUB) (1 - primalUB)) (finProdFinEquiv (⟨0, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L2 * Matrix.diagonal (fun i => (primald_L2 i : ℂ)) * primalL_L2ᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num

lemma primal_L2_ldl_row_3 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalB - primalUB) (-primalUB) (-primalUB) (1 - primalUB)) (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L2 * Matrix.diagonal (fun i => (primald_L2 i : ℂ)) * primalL_L2ᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      simp only [Matrix.one_apply]
      rw [Complex.ext_iff]; norm_num

lemma primal_L2_ldl_row_4 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalB - primalUB) (-primalUB) (-primalUB) (1 - primalUB)) (finProdFinEquiv (⟨1, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L2 * Matrix.diagonal (fun i => (primald_L2 i : ℂ)) * primalL_L2ᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      simp only [Matrix.one_apply]
      rw [Complex.ext_iff]; norm_num

lemma primal_L2_ldl_row_5 (b : Fin 2) (c : Fin 3) :
    (block2x2 (primalB - primalUB) (-primalUB) (-primalUB) (1 - primalUB)) (finProdFinEquiv (⟨1, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_L2 * Matrix.diagonal (fun i => (primald_L2 i : ℂ)) * primalL_L2ᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalB, primalUB, primalL_L2, primald_L2]
      simp only [Matrix.one_apply]
      rw [Complex.ext_iff]; norm_num

lemma primal_L2_ldl_eq : block2x2 (primalB - primalUB) (-primalUB) (-primalUB) (1 - primalUB) = primalL_L2 * Matrix.diagonal (fun i => (primald_L2 i : ℂ)) * primalL_L2ᴴ := by
  ext p q
  obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  fin_cases a <;> fin_cases r
  · exact primal_L2_ldl_row_0 b c
  · exact primal_L2_ldl_row_1 b c
  · exact primal_L2_ldl_row_2 b c
  · exact primal_L2_ldl_row_3 b c
  · exact primal_L2_ldl_row_4 b c
  · exact primal_L2_ldl_row_5 b c

lemma primal_L2_isPSD :
    IsPSD (block2x2 (primalB - primalUB) (-primalUB) (-primalUB) (1 - primalUB)) :=
  (isSOSMatrix_of_ldl _ primalL_L2 primald_L2
    (fun i => by fin_cases i <;> norm_num [primald_L2]) primal_L2_ldl_eq).isPSD

lemma primal_MT_ldl_row_0 (b : Fin 2) (c : Fin 3) :
    (block2x2 (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - ((1 / 2 : ℝ) : ℂ) • 1) (((1 / 4 : ℝ) : ℂ) • (primalA + Complex.I • primalUA - primalUB + (-Complex.I) • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + (-Complex.I) • primalUA - primalUB + Complex.I • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - 0)) (finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_MT * Matrix.diagonal (fun i => (primald_MT i : ℂ)) * primalL_MTᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [Matrix.one_apply, smul_eq_mul]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num

lemma primal_MT_ldl_row_1 (b : Fin 2) (c : Fin 3) :
    (block2x2 (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - ((1 / 2 : ℝ) : ℂ) • 1) (((1 / 4 : ℝ) : ℂ) • (primalA + Complex.I • primalUA - primalUB + (-Complex.I) • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + (-Complex.I) • primalUA - primalUB + Complex.I • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - 0)) (finProdFinEquiv (⟨0, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_MT * Matrix.diagonal (fun i => (primald_MT i : ℂ)) * primalL_MTᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [Matrix.one_apply, smul_eq_mul]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num

lemma primal_MT_ldl_row_2 (b : Fin 2) (c : Fin 3) :
    (block2x2 (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - ((1 / 2 : ℝ) : ℂ) • 1) (((1 / 4 : ℝ) : ℂ) • (primalA + Complex.I • primalUA - primalUB + (-Complex.I) • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + (-Complex.I) • primalUA - primalUB + Complex.I • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - 0)) (finProdFinEquiv (⟨0, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_MT * Matrix.diagonal (fun i => (primald_MT i : ℂ)) * primalL_MTᴴ) (finProdFinEquiv (⟨0, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [Matrix.one_apply, smul_eq_mul]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num

lemma primal_MT_ldl_row_3 (b : Fin 2) (c : Fin 3) :
    (block2x2 (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - ((1 / 2 : ℝ) : ℂ) • 1) (((1 / 4 : ℝ) : ℂ) • (primalA + Complex.I • primalUA - primalUB + (-Complex.I) • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + (-Complex.I) • primalUA - primalUB + Complex.I • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - 0)) (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_MT * Matrix.diagonal (fun i => (primald_MT i : ℂ)) * primalL_MTᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨0, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num

lemma primal_MT_ldl_row_4 (b : Fin 2) (c : Fin 3) :
    (block2x2 (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - ((1 / 2 : ℝ) : ℂ) • 1) (((1 / 4 : ℝ) : ℂ) • (primalA + Complex.I • primalUA - primalUB + (-Complex.I) • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + (-Complex.I) • primalUA - primalUB + Complex.I • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - 0)) (finProdFinEquiv (⟨1, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_MT * Matrix.diagonal (fun i => (primald_MT i : ℂ)) * primalL_MTᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨1, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num

lemma primal_MT_ldl_row_5 (b : Fin 2) (c : Fin 3) :
    (block2x2 (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - ((1 / 2 : ℝ) : ℂ) • 1) (((1 / 4 : ℝ) : ℂ) • (primalA + Complex.I • primalUA - primalUB + (-Complex.I) • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + (-Complex.I) • primalUA - primalUB + Complex.I • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - 0)) (finProdFinEquiv (⟨1, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) =
    (primalL_MT * Matrix.diagonal (fun i => (primald_MT i : ℂ)) * primalL_MTᴴ) (finProdFinEquiv (⟨1, by decide⟩, ⟨2, by decide⟩)) (finProdFinEquiv (b, c)) := by
  rw [block2x2_apply, mul_diagonal_mul_conjTranspose_apply, sum_fin_six]
  fin_cases b
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num
  · fin_cases c <;>
    · dsimp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.zero_apply, Matrix.of_apply, finProdFinEquiv, Equiv.coe_fn_mk, primalA, primalB, primalUA, primalUB, primalL_MT, primald_MT]
      simp only [smul_eq_mul]
      rw [Complex.ext_iff]; norm_num

lemma primal_MT_ldl_eq : block2x2 (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - ((1 / 2 : ℝ) : ℂ) • 1) (((1 / 4 : ℝ) : ℂ) • (primalA + Complex.I • primalUA - primalUB + (-Complex.I) • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + (-Complex.I) • primalUA - primalUB + Complex.I • primalB) - 0) (((1 / 4 : ℝ) : ℂ) • (primalA + primalUA + primalUB + primalB) - 0) = primalL_MT * Matrix.diagonal (fun i => (primald_MT i : ℂ)) * primalL_MTᴴ := by
  ext p q
  obtain ⟨⟨a, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective q
  fin_cases a <;> fin_cases r
  · exact primal_MT_ldl_row_0 b c
  · exact primal_MT_ldl_row_1 b c
  · exact primal_MT_ldl_row_2 b c
  · exact primal_MT_ldl_row_3 b c
  · exact primal_MT_ldl_row_4 b c
  · exact primal_MT_ldl_row_5 b c

lemma primal_MT_isPSD :
    IsPSD (blockToeplitz (fourPtFourier ![primalA, primalUA, primalUB, primalB]) 1 -
      zeroFreqBlock 1 (((1 / 2 : ℝ) : ℂ) • 1)) := by
  rw [blockToeplitz_one_eq_block2x2, zeroFreqBlock_one_eq_block2x2, block2x2_sub,
    fourPtFourier_zero, fourPtFourier_one, fourPtFourier_neg_one]
  exact (isSOSMatrix_of_ldl _ primalL_MT primald_MT
    (fun i => by fin_cases i <;> norm_num [primald_MT]) primal_MT_ldl_eq).isPSD

theorem q13Transpose_circleMonotone_lt_one :
    directedCircleDualMonotone (expTranspose q13GaussianExp) ≤ (7336887 / 7340032 : ℝ) ∧
    directedCircleDualMonotone (expTranspose q13GaussianExp) < 1 := by
  have hA_sos : IsSOSMatrix primalA := by
    rw [← primalLA_mul_eq]; exact isSOSMatrix_mul_conjTranspose primalLA
  have hB_sos : IsSOSMatrix primalB := by
    rw [← primalLB_mul_eq]; exact isSOSMatrix_mul_conjTranspose primalLB
  have hUA_herm : primalUA.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · dsimp only [primalUA, conjTranspose_apply, Matrix.of_apply]
      rw [Complex.ext_iff]; norm_num
  have hUB_herm : primalUB.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · dsimp only [primalUB, conjTranspose_apply, Matrix.of_apply]
      rw [Complex.ext_iff]; norm_num
  have hhalf_herm : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [conjTranspose_apply, Matrix.one_apply]
  have hfeas : IsDirectedCircleDualFeasible primalA primalB primalUA primalUB :=
    ⟨hA_sos, hB_sos, ⟨hUA_herm, primal_L1_isPSD⟩, ⟨hUB_herm, primal_L2_isPSD⟩,
     ⟨hhalf_herm, primal_MT_isPSD⟩⟩
  have hval : (Matrix.trace (expTranspose q13GaussianExp 0 * primalA +
      expTranspose q13GaussianExp 1 * primalB)).re =
      (7336887 / 7340032 : ℝ) := by
    simp only [expTranspose, q13GaussianExp, q13StateZ0, q13StateZ1, q13RawP, q13RawQ,
      q13Unitary, q13Ones, primalA, primalB, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, conjTranspose_apply,
      transpose_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul]
    norm_num
  have hmem : (7336887 / 7340032 : ℝ) ∈ DirectedCircleDualSet (expTranspose q13GaussianExp) :=
    ⟨primalA, primalB, primalUA, primalUB, hfeas, hval.symm⟩
  have hle : directedCircleDualMonotone (expTranspose q13GaussianExp) ≤ (7336887 / 7340032 : ℝ) :=
    csInf_le (directedCircleDualSet_bddBelow q13GaussianExp_isFaithful.transpose.isValid) hmem
  exact ⟨hle, lt_of_le_of_lt hle (by norm_num)⟩

/-! ### 3B. Dual Certificate Proving `1 < directedCircleDualMonotone q13GaussianExp` -/

/-- Extract the `(a, b)`-th `d × d` sub-block of a `2d × 2d` matrix (`a, b ∈ Fin 2`). -/
def subBlock2x2 {d : ℕ} (Y : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (a b : Fin 2) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => Y (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j))

lemma trace_block2x2_mul {d : ℕ} (M00 M01 M10 M11 : Matrix (Fin d) (Fin d) ℂ)
    (Y : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) :
    Matrix.trace (block2x2 M00 M01 M10 M11 * Y) =
      Matrix.trace (M00 * subBlock2x2 Y 0 0) +
      Matrix.trace (M01 * subBlock2x2 Y 1 0) +
      Matrix.trace (M10 * subBlock2x2 Y 0 1) +
      Matrix.trace (M11 * subBlock2x2 Y 1 1) := by
  have hunit : ∀ (a b : Fin 2) (M : Matrix (Fin d) (Fin d) ℂ),
      Matrix.trace ((matrixUnit a b ⊗ₘ M) * Y) = Matrix.trace (M * subBlock2x2 Y b a) := by
    intro a b M
    unfold Matrix.trace Matrix.diag subBlock2x2
    simp only [Matrix.mul_apply, matTensor_apply, matrixUnit, Matrix.of_apply]
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        exact Finset.sum_eq_zero fun j _ => by simp [hb']
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun i _ => ?_
      exact Finset.sum_eq_zero fun q _ => by simp [ha']
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  unfold block2x2
  simp only [Matrix.add_mul, trace_add, hunit]

def dualGT : Matrix (Fin (2 * 3)) (Fin 4) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (127 / 256 : ℂ) - (169 / 512 : ℂ) * Complex.I
    | 0, 1 => (27 / 32 : ℂ) + (151 / 256 : ℂ) * Complex.I
    | 0, 2 => (-25 / 512 : ℂ) - (27 / 64 : ℂ) * Complex.I
    | 0, 3 => (405 / 512 : ℂ) - (17 / 128 : ℂ) * Complex.I
    | 1, 0 => (-21 / 512 : ℂ) + (165 / 512 : ℂ) * Complex.I
    | 1, 1 => (-39 / 256 : ℂ) + (1 / 128 : ℂ) * Complex.I
    | 1, 2 => (111 / 512 : ℂ) - (27 / 256 : ℂ) * Complex.I
    | 1, 3 => (79 / 512 : ℂ) + (5 / 16 : ℂ) * Complex.I
    | 2, 0 => (13 / 256 : ℂ) + (27 / 256 : ℂ) * Complex.I
    | 2, 1 => (-45 / 512 : ℂ) + (31 / 128 : ℂ) * Complex.I
    | 2, 2 => (37 / 256 : ℂ) - (1 / 512 : ℂ) * Complex.I
    | 2, 3 => (19 / 512 : ℂ) + (129 / 512 : ℂ) * Complex.I
    | 3, 0 => (-19 / 128 : ℂ) - (45 / 512 : ℂ) * Complex.I
    | 3, 1 => (51 / 512 : ℂ) - (151 / 512 : ℂ) * Complex.I
    | 3, 2 => (-47 / 512 : ℂ) + (5 / 128 : ℂ) * Complex.I
    | 3, 3 => (-45 / 512 : ℂ) - (93 / 512 : ℂ) * Complex.I
    | 4, 0 => (-37 / 512 : ℂ) - (31 / 256 : ℂ) * Complex.I
    | 4, 1 => (13 / 256 : ℂ) - (113 / 512 : ℂ) * Complex.I
    | 4, 2 => (-71 / 512 : ℂ) + (13 / 256 : ℂ) * Complex.I
    | 4, 3 => (-7 / 64 : ℂ) - (59 / 256 : ℂ) * Complex.I
    | 5, 0 => (-17 / 256 : ℂ) - (61 / 512 : ℂ) * Complex.I
    | 5, 1 => (1 / 16 : ℂ) - (27 / 128 : ℂ) * Complex.I
    | 5, 2 => (-17 / 128 : ℂ) + (11 / 256 : ℂ) * Complex.I
    | 5, 3 => (-3 / 32 : ℂ) - (57 / 256 : ℂ) * Complex.I
    | _, _ => 0

def dualG1 : Matrix (Fin (2 * 3)) (Fin 4) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (101 / 512 : ℂ) - (5 / 32 : ℂ) * Complex.I
    | 0, 1 => (25 / 64 : ℂ) + (63 / 256 : ℂ) * Complex.I
    | 0, 2 => (-9 / 512 : ℂ) - (91 / 512 : ℂ) * Complex.I
    | 0, 3 => (173 / 512 : ℂ) - (29 / 512 : ℂ) * Complex.I
    | 1, 0 => (1 / 64 : ℂ) + (23 / 512 : ℂ) * Complex.I
    | 1, 1 => (15 / 256 : ℂ) - (1 / 64 : ℂ) * Complex.I
    | 1, 2 => (7 / 256 : ℂ) - (19 / 256 : ℂ) * Complex.I
    | 1, 3 => (15 / 128 : ℂ) + (5 / 256 : ℂ) * Complex.I
    | 2, 0 => (1 / 128 : ℂ) - (1 / 64 : ℂ) * Complex.I
    | 2, 1 => (3 / 128 : ℂ) + (5 / 512 : ℂ) * Complex.I
    | 2, 2 => (-3 / 512 : ℂ) - (1 / 256 : ℂ) * Complex.I
    | 2, 3 => (5 / 512 : ℂ) - (5 / 512 : ℂ) * Complex.I
    | 3, 0 => (97 / 1024 : ℂ) - (85 / 1024 : ℂ) * Complex.I
    | 3, 1 => (183 / 1024 : ℂ) + (101 / 1024 : ℂ) * Complex.I
    | 3, 2 => (-27 / 1024 : ℂ) - (81 / 1024 : ℂ) * Complex.I
    | 3, 3 => (19 / 128 : ℂ) - (55 / 1024 : ℂ) * Complex.I
    | 4, 0 => (25 / 1024 : ℂ) + (41 / 512 : ℂ) * Complex.I
    | 4, 1 => (-25 / 1024 : ℂ) + (23 / 512 : ℂ) * Complex.I
    | 4, 2 => (57 / 1024 : ℂ) - (49 / 1024 : ℂ) * Complex.I
    | 4, 3 => (77 / 1024 : ℂ) + (21 / 256 : ℂ) * Complex.I
    | 5, 0 => (79 / 1024 : ℂ) + (9 / 256 : ℂ) * Complex.I
    | 5, 1 => (39 / 1024 : ℂ) + (73 / 512 : ℂ) * Complex.I
    | 5, 2 => (29 / 512 : ℂ) - (65 / 1024 : ℂ) * Complex.I
    | 5, 3 => (123 / 1024 : ℂ) + (91 / 1024 : ℂ) * Complex.I
    | _, _ => 0

def dualG2 : Matrix (Fin (2 * 3)) (Fin 4) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (47 / 256 : ℂ) - (11 / 128 : ℂ) * Complex.I
    | 0, 1 => (59 / 256 : ℂ) + (111 / 512 : ℂ) * Complex.I
    | 0, 2 => (-7 / 512 : ℂ) - (71 / 512 : ℂ) * Complex.I
    | 0, 3 => (131 / 512 : ℂ) - (1 / 32 : ℂ) * Complex.I
    | 1, 0 => (5 / 512 : ℂ) + (5 / 32 : ℂ) * Complex.I
    | 1, 1 => (-47 / 512 : ℂ) + (39 / 512 : ℂ) * Complex.I
    | 1, 2 => (61 / 512 : ℂ) - (23 / 512 : ℂ) * Complex.I
    | 1, 3 => (39 / 512 : ℂ) + (95 / 512 : ℂ) * Complex.I
    | 2, 0 => (11 / 512 : ℂ) + (1 / 8 : ℂ) * Complex.I
    | 2, 1 => (-35 / 256 : ℂ) + (87 / 512 : ℂ) * Complex.I
    | 2, 2 => (33 / 256 : ℂ) + (1 / 64 : ℂ) * Complex.I
    | 2, 3 => (-3 / 512 : ℂ) + (29 / 128 : ℂ) * Complex.I
    | 3, 0 => (71 / 512 : ℂ) - (9 / 256 : ℂ) * Complex.I
    | 3, 1 => (145 / 1024 : ℂ) + (231 / 1024 : ℂ) * Complex.I
    | 3, 2 => (9 / 256 : ℂ) - (47 / 512 : ℂ) * Complex.I
    | 3, 3 => (47 / 256 : ℂ) + (57 / 1024 : ℂ) * Complex.I
    | 4, 0 => (3 / 512 : ℂ) + (67 / 1024 : ℂ) * Complex.I
    | 4, 1 => (-5 / 512 : ℂ) + (39 / 1024 : ℂ) * Complex.I
    | 4, 2 => (15 / 256 : ℂ) - (17 / 512 : ℂ) * Complex.I
    | 4, 3 => (57 / 1024 : ℂ) + (11 / 128 : ℂ) * Complex.I
    | 5, 0 => (19 / 512 : ℂ) - (13 / 1024 : ℂ) * Complex.I
    | 5, 1 => (63 / 1024 : ℂ) + (29 / 512 : ℂ) * Complex.I
    | 5, 2 => (5 / 512 : ℂ) - (39 / 1024 : ℂ) * Complex.I
    | 5, 3 => (73 / 1024 : ℂ) + (11 / 1024 : ℂ) * Complex.I
    | _, _ => 0

def dualYT : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (586835 / 262144 : ℂ)
    | 0, 1 => (-35703 / 262144 : ℂ) - (159143 / 262144 : ℂ) * Complex.I
    | 0, 2 => (12775 / 262144 : ℂ) - (77407 / 131072 : ℂ) * Complex.I
    | 0, 3 => (-50315 / 262144 : ℂ) + (156285 / 262144 : ℂ) * Complex.I
    | 0, 4 => (-40311 / 262144 : ℂ) + (146253 / 262144 : ℂ) * Complex.I
    | 0, 5 => (-31859 / 262144 : ℂ) + (17779 / 32768 : ℂ) * Complex.I
    | 1, 0 => (-35703 / 262144 : ℂ) + (159143 / 262144 : ℂ) * Complex.I
    | 1, 1 => (20211 / 65536 : ℂ)
    | 1, 2 => (42779 / 262144 : ℂ) + (485 / 32768 : ℂ) * Complex.I
    | 1, 3 => (-35143 / 262144 : ℂ) - (12297 / 131072 : ℂ) * Complex.I
    | 1, 4 => (-22261 / 131072 : ℂ) - (14807 / 262144 : ℂ) * Complex.I
    | 1, 5 => (-43047 / 262144 : ℂ) - (12631 / 262144 : ℂ) * Complex.I
    | 2, 0 => (12775 / 262144 : ℂ) + (77407 / 131072 : ℂ) * Complex.I
    | 2, 1 => (42779 / 262144 : ℂ) - (485 / 32768 : ℂ) * Complex.I
    | 2, 2 => (2717 / 16384 : ℂ)
    | 2, 3 => (-41775 / 262144 : ℂ) - (2219 / 65536 : ℂ) * Complex.I
    | 2, 4 => (-20529 / 131072 : ℂ) - (4541 / 131072 : ℂ) * Complex.I
    | 2, 5 => (-19841 / 131072 : ℂ) - (841 / 32768 : ℂ) * Complex.I
    | 3, 0 => (-50315 / 262144 : ℂ) - (156285 / 262144 : ℂ) * Complex.I
    | 3, 1 => (-35143 / 262144 : ℂ) + (12297 / 131072 : ℂ) * Complex.I
    | 3, 2 => (-41775 / 262144 : ℂ) + (2219 / 65536 : ℂ) * Complex.I
    | 3, 3 => (23243 / 131072 : ℂ)
    | 3, 4 => (20671 / 131072 : ℂ) - (755 / 131072 : ℂ) * Complex.I
    | 3, 5 => (39667 / 262144 : ℂ) - (1711 / 131072 : ℂ) * Complex.I
    | 4, 0 => (-40311 / 262144 : ℂ) - (146253 / 262144 : ℂ) * Complex.I
    | 4, 1 => (-22261 / 131072 : ℂ) + (14807 / 262144 : ℂ) * Complex.I
    | 4, 2 => (-20529 / 131072 : ℂ) + (4541 / 131072 : ℂ) * Complex.I
    | 4, 3 => (20671 / 131072 : ℂ) + (755 / 131072 : ℂ) * Complex.I
    | 4, 4 => (41435 / 262144 : ℂ)
    | 4, 5 => (619 / 4096 : ℂ) - (1883 / 262144 : ℂ) * Complex.I
    | 5, 0 => (-31859 / 262144 : ℂ) - (17779 / 32768 : ℂ) * Complex.I
    | 5, 1 => (-43047 / 262144 : ℂ) + (12631 / 262144 : ℂ) * Complex.I
    | 5, 2 => (-19841 / 131072 : ℂ) + (841 / 32768 : ℂ) * Complex.I
    | 5, 3 => (39667 / 262144 : ℂ) + (1711 / 131072 : ℂ) * Complex.I
    | 5, 4 => (619 / 4096 : ℂ) + (1883 / 262144 : ℂ) * Complex.I
    | 5, 5 => (37973 / 262144 : ℂ)
    | _, _ => 0

def dualY1 : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (111609 / 262144 : ℂ)
    | 0, 1 => (8691 / 131072 : ℂ) - (2669 / 262144 : ℂ) * Complex.I
    | 0, 2 => (5293 / 262144 : ℂ) + (1975 / 262144 : ℂ) * Complex.I
    | 0, 3 => (25357 / 131072 : ℂ) + (5259 / 262144 : ℂ) * Complex.I
    | 0, 4 => (1449 / 65536 : ℂ) - (45025 / 524288 : ℂ) * Complex.I
    | 0, 5 => (1729 / 16384 : ℂ) - (59415 / 524288 : ℂ) * Complex.I
    | 1, 0 => (8691 / 131072 : ℂ) + (2669 / 262144 : ℂ) * Complex.I
    | 1, 1 => (6897 / 262144 : ℂ)
    | 1, 2 => (113 / 65536 : ℂ) + (201 / 131072 : ℂ) * Complex.I
    | 1, 3 => (14773 / 524288 : ℂ) + (5397 / 524288 : ℂ) * Complex.I
    | 1, 4 => (71 / 4096 : ℂ) - (7011 / 524288 : ℂ) * Complex.I
    | 1, 5 => (6517 / 262144 : ℂ) - (8687 / 524288 : ℂ) * Complex.I
    | 2, 0 => (5293 / 262144 : ℂ) - (1975 / 262144 : ℂ) * Complex.I
    | 2, 1 => (113 / 65536 : ℂ) - (201 / 131072 : ℂ) * Complex.I
    | 2, 2 => (39 / 32768 : ℂ)
    | 2, 3 => (5047 / 524288 : ℂ) - (1407 / 524288 : ℂ) * Complex.I
    | 2, 4 => (-367 / 262144 : ℂ) - (2271 / 524288 : ℂ) * Complex.I
    | 2, 5 => (671 / 262144 : ℂ) - (1857 / 262144 : ℂ) * Complex.I
    | 3, 0 => (25357 / 131072 : ℂ) - (5259 / 262144 : ℂ) * Complex.I
    | 3, 1 => (14773 / 524288 : ℂ) - (5397 / 524288 : ℂ) * Complex.I
    | 3, 2 => (5047 / 524288 : ℂ) + (1407 / 524288 : ℂ) * Complex.I
    | 3, 3 => (93743 / 1048576 : ℂ)
    | 3, 4 => (315 / 65536 : ℂ) - (43965 / 1048576 : ℂ) * Complex.I
    | 3, 5 => (10969 / 262144 : ℂ) - (15009 / 262144 : ℂ) * Complex.I
    | 4, 0 => (1449 / 65536 : ℂ) + (45025 / 524288 : ℂ) * Complex.I
    | 4, 1 => (71 / 4096 : ℂ) + (7011 / 524288 : ℂ) * Complex.I
    | 4, 2 => (-367 / 262144 : ℂ) + (2271 / 524288 : ℂ) * Complex.I
    | 4, 3 => (315 / 65536 : ℂ) + (43965 / 1048576 : ℂ) * Complex.I
    | 4, 4 => (28725 / 1048576 : ℂ)
    | 4, 5 => (17137 / 524288 : ℂ) + (7605 / 524288 : ℂ) * Complex.I
    | 5, 0 => (1729 / 16384 : ℂ) + (59415 / 524288 : ℂ) * Complex.I
    | 5, 1 => (6517 / 262144 : ℂ) + (8687 / 524288 : ℂ) * Complex.I
    | 5, 2 => (671 / 262144 : ℂ) + (1857 / 262144 : ℂ) * Complex.I
    | 5, 3 => (10969 / 262144 : ℂ) + (15009 / 262144 : ℂ) * Complex.I
    | 5, 4 => (17137 / 524288 : ℂ) - (7605 / 524288 : ℂ) * Complex.I
    | 5, 5 => (61373 / 1048576 : ℂ)
    | _, _ => 0

def dualY2 : Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (14881 / 65536 : ℂ)
    | 0, 1 => (33 / 16384 : ℂ) - (2195 / 16384 : ℂ) * Complex.I
    | 0, 2 => (-229 / 16384 : ℂ) - (22157 / 131072 : ℂ) * Complex.I
    | 0, 3 => (87821 / 524288 : ℂ) - (6929 / 131072 : ℂ) * Complex.I
    | 0, 4 => (4409 / 262144 : ℂ) - (7303 / 131072 : ℂ) * Complex.I
    | 0, 5 => (15051 / 262144 : ℂ) - (3893 / 524288 : ℂ) * Complex.I
    | 1, 0 => (33 / 16384 : ℂ) + (2195 / 16384 : ℂ) * Complex.I
    | 1, 1 => (24951 / 262144 : ℂ)
    | 1, 2 => (26603 / 262144 : ℂ) - (153 / 8192 : ℂ) * Complex.I
    | 1, 3 => (17129 / 524288 : ℂ) + (48595 / 524288 : ℂ) * Complex.I
    | 1, 4 => (11203 / 262144 : ℂ) + (4265 / 524288 : ℂ) * Complex.I
    | 1, 5 => (1925 / 262144 : ℂ) + (16943 / 524288 : ℂ) * Complex.I
    | 2, 0 => (-229 / 16384 : ℂ) + (22157 / 131072 : ℂ) * Complex.I
    | 2, 1 => (26603 / 262144 : ℂ) + (153 / 8192 : ℂ) * Complex.I
    | 2, 2 => (34571 / 262144 : ℂ)
    | 2, 3 => (16877 / 524288 : ℂ) + (16685 / 131072 : ℂ) * Complex.I
    | 2, 4 => (5543 / 131072 : ℂ) + (11107 / 524288 : ℂ) * Complex.I
    | 2, 5 => (1627 / 524288 : ℂ) + (23271 / 524288 : ℂ) * Complex.I
    | 3, 0 => (87821 / 524288 : ℂ) + (6929 / 131072 : ℂ) * Complex.I
    | 3, 1 => (17129 / 524288 : ℂ) - (48595 / 524288 : ℂ) * Complex.I
    | 3, 2 => (16877 / 524288 : ℂ) - (16685 / 131072 : ℂ) * Complex.I
    | 3, 3 => (144571 / 1048576 : ℂ)
    | 3, 4 => (27087 / 1048576 : ℂ) - (17703 / 524288 : ℂ) * Complex.I
    | 3, 5 => (23387 / 524288 : ℂ) + (4589 / 524288 : ℂ) * Complex.I
    | 4, 0 => (4409 / 262144 : ℂ) + (7303 / 131072 : ℂ) * Complex.I
    | 4, 1 => (11203 / 262144 : ℂ) - (4265 / 524288 : ℂ) * Complex.I
    | 4, 2 => (5543 / 131072 : ℂ) - (11107 / 524288 : ℂ) * Complex.I
    | 4, 3 => (27087 / 1048576 : ℂ) + (17703 / 524288 : ℂ) * Complex.I
    | 4, 4 => (21895 / 1048576 : ℂ)
    | 4, 5 => (2011 / 262144 : ℂ) + (6729 / 524288 : ℂ) * Complex.I
    | 5, 0 => (15051 / 262144 : ℂ) + (3893 / 524288 : ℂ) * Complex.I
    | 5, 1 => (1925 / 262144 : ℂ) - (16943 / 524288 : ℂ) * Complex.I
    | 5, 2 => (1627 / 524288 : ℂ) - (23271 / 524288 : ℂ) * Complex.I
    | 5, 3 => (23387 / 524288 : ℂ) - (4589 / 524288 : ℂ) * Complex.I
    | 5, 4 => (2011 / 262144 : ℂ) - (6729 / 524288 : ℂ) * Complex.I
    | 5, 5 => (16017 / 1048576 : ℂ)
    | _, _ => 0

lemma dualGT_mul_row_0 (j : Fin (2 * 3)) :
    (dualGT * dualGTᴴ) ⟨0, by decide⟩ j = dualYT ⟨0, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualGT, dualYT, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualGT_mul_row_1 (j : Fin (2 * 3)) :
    (dualGT * dualGTᴴ) ⟨1, by decide⟩ j = dualYT ⟨1, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualGT, dualYT, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualGT_mul_row_2 (j : Fin (2 * 3)) :
    (dualGT * dualGTᴴ) ⟨2, by decide⟩ j = dualYT ⟨2, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualGT, dualYT, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualGT_mul_row_3 (j : Fin (2 * 3)) :
    (dualGT * dualGTᴴ) ⟨3, by decide⟩ j = dualYT ⟨3, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualGT, dualYT, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualGT_mul_row_4 (j : Fin (2 * 3)) :
    (dualGT * dualGTᴴ) ⟨4, by decide⟩ j = dualYT ⟨4, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualGT, dualYT, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualGT_mul_row_5 (j : Fin (2 * 3)) :
    (dualGT * dualGTᴴ) ⟨5, by decide⟩ j = dualYT ⟨5, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualGT, dualYT, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualGT_mul_eq : dualGT * dualGTᴴ = dualYT := by
  ext i j
  fin_cases i
  · exact dualGT_mul_row_0 j
  · exact dualGT_mul_row_1 j
  · exact dualGT_mul_row_2 j
  · exact dualGT_mul_row_3 j
  · exact dualGT_mul_row_4 j
  · exact dualGT_mul_row_5 j

lemma dualG1_mul_row_0 (j : Fin (2 * 3)) :
    (dualG1 * dualG1ᴴ) ⟨0, by decide⟩ j = dualY1 ⟨0, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG1, dualY1, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG1_mul_row_1 (j : Fin (2 * 3)) :
    (dualG1 * dualG1ᴴ) ⟨1, by decide⟩ j = dualY1 ⟨1, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG1, dualY1, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG1_mul_row_2 (j : Fin (2 * 3)) :
    (dualG1 * dualG1ᴴ) ⟨2, by decide⟩ j = dualY1 ⟨2, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG1, dualY1, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG1_mul_row_3 (j : Fin (2 * 3)) :
    (dualG1 * dualG1ᴴ) ⟨3, by decide⟩ j = dualY1 ⟨3, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG1, dualY1, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG1_mul_row_4 (j : Fin (2 * 3)) :
    (dualG1 * dualG1ᴴ) ⟨4, by decide⟩ j = dualY1 ⟨4, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG1, dualY1, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG1_mul_row_5 (j : Fin (2 * 3)) :
    (dualG1 * dualG1ᴴ) ⟨5, by decide⟩ j = dualY1 ⟨5, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG1, dualY1, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG1_mul_eq : dualG1 * dualG1ᴴ = dualY1 := by
  ext i j
  fin_cases i
  · exact dualG1_mul_row_0 j
  · exact dualG1_mul_row_1 j
  · exact dualG1_mul_row_2 j
  · exact dualG1_mul_row_3 j
  · exact dualG1_mul_row_4 j
  · exact dualG1_mul_row_5 j

lemma dualG2_mul_row_0 (j : Fin (2 * 3)) :
    (dualG2 * dualG2ᴴ) ⟨0, by decide⟩ j = dualY2 ⟨0, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG2, dualY2, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG2_mul_row_1 (j : Fin (2 * 3)) :
    (dualG2 * dualG2ᴴ) ⟨1, by decide⟩ j = dualY2 ⟨1, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG2, dualY2, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG2_mul_row_2 (j : Fin (2 * 3)) :
    (dualG2 * dualG2ᴴ) ⟨2, by decide⟩ j = dualY2 ⟨2, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG2, dualY2, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG2_mul_row_3 (j : Fin (2 * 3)) :
    (dualG2 * dualG2ᴴ) ⟨3, by decide⟩ j = dualY2 ⟨3, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG2, dualY2, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG2_mul_row_4 (j : Fin (2 * 3)) :
    (dualG2 * dualG2ᴴ) ⟨4, by decide⟩ j = dualY2 ⟨4, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG2, dualY2, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG2_mul_row_5 (j : Fin (2 * 3)) :
    (dualG2 * dualG2ᴴ) ⟨5, by decide⟩ j = dualY2 ⟨5, by decide⟩ j := by
  fin_cases j <;>
  · rw [Matrix.mul_apply, sum_fin_four]
    dsimp only [conjTranspose_apply, dualG2, dualY2, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualG2_mul_eq : dualG2 * dualG2ᴴ = dualY2 := by
  ext i j
  fin_cases i
  · exact dualG2_mul_row_0 j
  · exact dualG2_mul_row_1 j
  · exact dualG2_mul_row_2 j
  · exact dualG2_mul_row_3 j
  · exact dualG2_mul_row_4 j
  · exact dualG2_mul_row_5 j

def dualCA : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • (subBlock2x2 dualYT 0 0 + subBlock2x2 dualYT 1 1 +
    subBlock2x2 dualYT 0 1 + subBlock2x2 dualYT 1 0) + subBlock2x2 dualY1 0 0

def dualCB : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • (subBlock2x2 dualYT 0 0 + subBlock2x2 dualYT 1 1 +
    Complex.I • (subBlock2x2 dualYT 0 1 - subBlock2x2 dualYT 1 0)) + subBlock2x2 dualY2 0 0

def dualCUA : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • (subBlock2x2 dualYT 0 0 + subBlock2x2 dualYT 1 1 -
    Complex.I • (subBlock2x2 dualYT 0 1 - subBlock2x2 dualYT 1 0)) -
  (subBlock2x2 dualY1 0 0 + subBlock2x2 dualY1 0 1 + subBlock2x2 dualY1 1 0 + subBlock2x2 dualY1 1 1)

def dualCUB : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • (subBlock2x2 dualYT 0 0 + subBlock2x2 dualYT 1 1 -
    subBlock2x2 dualYT 0 1 - subBlock2x2 dualYT 1 0) -
  (subBlock2x2 dualY2 0 0 + subBlock2x2 dualY2 0 1 + subBlock2x2 dualY2 1 0 + subBlock2x2 dualY2 1 1)

def dualL_ZA : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (1 : ℂ)
    | 1, 0 => (78351 / 1133785 : ℂ) - (131586 / 1133785 : ℂ) * Complex.I
    | 1, 1 => (1 : ℂ)
    | 2, 0 => (1092 / 226757 : ℂ) + (210756 / 1133785 : ℂ) * Complex.I
    | 2, 1 => (-1514270667 / 86083053974 : ℂ) + (25475541 / 43041526987 : ℂ) * Complex.I
    | 2, 2 => (1 : ℂ)
    | _, _ => 0

def duald_ZA (i : Fin 3) : ℝ := match i.val with
  | 0 => (1133785 / 286261248 : ℝ)
  | 1 => (43041526987 / 81139677265920 : ℝ)
  | 2 => (16898648937811 / 48129379809079296 : ℝ)
  | _ => 0

def dualL_ZB : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => match i.val, j.val with
    | 0, 0 => (1 : ℂ)
    | 1, 0 => (-360396 / 526865 : ℂ) + (265907 / 526865 : ℂ) * Complex.I
    | 1, 1 => (1 : ℂ)
    | 2, 0 => (-24758 / 105373 : ℂ) + (246712 / 526865 : ℂ) * Complex.I
    | 2, 1 => (-2495195412 / 29506508155 : ℂ) + (1295069551 / 29506508155 : ℂ) * Complex.I
    | 2, 2 => (1 : ℂ)
    | _, _ => 0

def duald_ZB (i : Fin 3) : ℝ := match i.val with
  | 0 => (526865 / 286261248 : ℝ)
  | 1 => (5901301631 / 15082103242752 : ℝ)
  | 2 => (4662107221829831 / 8446569848572477440 : ℝ)
  | _ => 0

lemma dualCUA_eq_zero : dualCUA = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [dualCUA, subBlock2x2, finProdFinEquiv, Equiv.coe_fn_mk,
      Fin.val_zero, Fin.val_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
    dsimp only [dualYT, dualY1, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dualCUB_eq_zero : dualCUB = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [dualCUB, subBlock2x2, finProdFinEquiv, Equiv.coe_fn_mk,
      Fin.val_zero, Fin.val_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.zero_apply, smul_eq_mul]
    dsimp only [dualYT, dualY2, Matrix.of_apply]
    rw [Complex.ext_iff]; norm_num

lemma dual_ZA_isSOS : IsSOSMatrix (q13StateZ0 - dualCA) := by
  have heq : q13StateZ0 - dualCA =
      dualL_ZA * Matrix.diagonal (fun i => (duald_ZA i : ℂ)) * dualL_ZAᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · rw [mul_diagonal_mul_conjTranspose_apply, sum_fin_three]
      simp only [q13StateZ0, q13RawP, dualCA, subBlock2x2, finProdFinEquiv, Equiv.coe_fn_mk,
        Fin.val_zero, Fin.val_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.of_apply, smul_eq_mul]
      dsimp only [dualYT, dualY1, dualL_ZA, duald_ZA, Matrix.of_apply]
      rw [Complex.ext_iff]; norm_num
  exact isSOSMatrix_of_ldl _ dualL_ZA duald_ZA
    (fun i => by fin_cases i <;> norm_num [duald_ZA]) heq

lemma dual_ZB_isSOS : IsSOSMatrix (q13StateZ1 - dualCB) := by
  have heq : q13StateZ1 - dualCB =
      dualL_ZB * Matrix.diagonal (fun i => (duald_ZB i : ℂ)) * dualL_ZBᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · rw [mul_diagonal_mul_conjTranspose_apply, sum_fin_three]
      simp only [q13StateZ1, q13RawQ, q13RawP, q13Unitary, q13Ones,
        dualCB, subBlock2x2, finProdFinEquiv, Equiv.coe_fn_mk,
        Fin.val_zero, Fin.val_one, Matrix.mul_apply, sum_fin_three, conjTranspose_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      dsimp only [dualYT, dualY2, dualL_ZB, duald_ZB, Matrix.of_apply]
      rw [Complex.ext_iff]; norm_num
  exact isSOSMatrix_of_ldl _ dualL_ZB duald_ZB
    (fun i => by fin_cases i <;> norm_num [duald_ZB]) heq

def dualConstC : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * Matrix.trace (subBlock2x2 dualYT 0 0) -
    Matrix.trace (subBlock2x2 dualY1 1 1) -
    Matrix.trace (subBlock2x2 dualY2 1 1)

lemma dualConstC_re : dualConstC.re = (527989 / 524288 : ℝ) := by
  simp only [dualConstC, dualYT, dualY1, dualY2, subBlock2x2, finProdFinEquiv, Equiv.coe_fn_mk,
    Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.of_apply]
  norm_num

theorem one_lt_q13_circleMonotone :
    (527989 / 524288 : ℝ) ≤ directedCircleDualMonotone q13GaussianExp ∧
    1 < directedCircleDualMonotone q13GaussianExp := by
  have hYT_sos : IsSOSMatrix dualYT := by
    rw [← dualGT_mul_eq]; exact isSOSMatrix_mul_conjTranspose dualGT
  have hY1_sos : IsSOSMatrix dualY1 := by
    rw [← dualG1_mul_eq]; exact isSOSMatrix_mul_conjTranspose dualG1
  have hY2_sos : IsSOSMatrix dualY2 := by
    rw [← dualG2_mul_eq]; exact isSOSMatrix_mul_conjTranspose dualG2
  have hle : (527989 / 524288 : ℝ) ≤ directedCircleDualMonotone q13GaussianExp := by
    apply le_csInf (directedCircleDualSet_nonempty q13GaussianExp)
    rintro val ⟨A, B, U_A, U_B, ⟨hA_sos, hB_sos, hPA, hPB, hCir⟩, rfl⟩
    dsimp only [q13GaussianExp, Matrix.cons_val_zero, Matrix.cons_val_one]
    let P1 := block2x2 (A - U_A) (-U_A) (-U_A) (1 - U_A)
    let P2 := block2x2 (B - U_B) (-U_B) (-U_B) (1 - U_B)
    let PT := blockToeplitz (fourPtFourier ![A, U_A, U_B, B]) 1 -
      zeroFreqBlock 1 (((1 / 2 : ℝ) : ℂ) • 1)
    have h1_nn : 0 ≤ (Matrix.trace (P1 * dualY1)).re :=
      trace_mul_sos_re_nonneg hPA.2 hY1_sos
    have h2_nn : 0 ≤ (Matrix.trace (P2 * dualY2)).re :=
      trace_mul_sos_re_nonneg hPB.2 hY2_sos
    have hT_nn : 0 ≤ (Matrix.trace (PT * dualYT)).re :=
      trace_mul_sos_re_nonneg hCir.2 hYT_sos
    have hZA_nn : 0 ≤ (Matrix.trace (A * (q13StateZ0 - dualCA))).re :=
      trace_mul_sos_re_nonneg hA_sos.isPSD dual_ZA_isSOS
    have hZB_nn : 0 ≤ (Matrix.trace (B * (q13StateZ1 - dualCB))).re :=
      trace_mul_sos_re_nonneg hB_sos.isPSD dual_ZB_isSOS
    have hlag : Matrix.trace (PT * dualYT) + Matrix.trace (P1 * dualY1) + Matrix.trace (P2 * dualY2) +
        Matrix.trace (A * (q13StateZ0 - dualCA)) + Matrix.trace (B * (q13StateZ1 - dualCB)) =
        Matrix.trace (q13StateZ0 * A + q13StateZ1 * B) - dualConstC := by
      have hPT_eq : PT = block2x2
          (((1 / 4 : ℝ) : ℂ) • (A + U_A + U_B + B) - ((1 / 2 : ℝ) : ℂ) • 1)
          (((1 / 4 : ℝ) : ℂ) • (A + Complex.I • U_A - U_B + (-Complex.I) • B))
          (((1 / 4 : ℝ) : ℂ) • (A + (-Complex.I) • U_A - U_B + Complex.I • B))
          (((1 / 4 : ℝ) : ℂ) • (A + U_A + U_B + B)) := by
        dsimp [PT]
        rw [blockToeplitz_one_eq_block2x2, zeroFreqBlock_one_eq_block2x2, block2x2_sub,
          fourPtFourier_zero, fourPtFourier_one, fourPtFourier_neg_one]
        simp only [sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
        rfl
      have htr_id : Matrix.trace (A * dualCA) + Matrix.trace (B * dualCB) +
          Matrix.trace (U_A * dualCUA) + Matrix.trace (U_B * dualCUB) - dualConstC =
          Matrix.trace (PT * dualYT) + Matrix.trace (P1 * dualY1) + Matrix.trace (P2 * dualY2) := by
        rw [hPT_eq]
        dsimp [P1, P2, dualCA, dualCB, dualCUA, dualCUB, dualConstC]
        rw [trace_block2x2_mul, trace_block2x2_mul, trace_block2x2_mul]
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul,
          Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.one_mul,
          trace_sub, trace_add, trace_neg, trace_smul]
        simp only [smul_eq_mul]
        push_cast
        simp only [Complex.real_smul]
        push_cast
        ring
      simp only [dualCUA_eq_zero, dualCUB_eq_zero, Matrix.mul_zero, trace_zero, add_zero] at htr_id
      have hA_comb : Matrix.trace (A * dualCA) + Matrix.trace (A * (q13StateZ0 - dualCA)) =
          Matrix.trace (q13StateZ0 * A) := by
        rw [← trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.trace_mul_comm]
      have hB_comb : Matrix.trace (B * dualCB) + Matrix.trace (B * (q13StateZ1 - dualCB)) =
          Matrix.trace (q13StateZ1 * B) := by
        rw [← trace_add, ← Matrix.mul_add, add_sub_cancel, Matrix.trace_mul_comm]
      rw [trace_add]
      linear_combination -htr_id + hA_comb + hB_comb
    have hre := congrArg Complex.re hlag
    rw [Complex.sub_re, dualConstC_re] at hre
    simp only [Complex.add_re] at hre
    linarith
  exact ⟨hle, lt_of_lt_of_le (by norm_num) hle⟩

/-- Entrywise complex conjugation of a `CPTPMap` yields a valid `CPTPMap` mapping `ρᵀ ↦ (Φ(ρ))ᵀ`
    whenever `ρ` and `Φ(ρ)` are Hermitian! -/
def cptpConj {d₁ d₂ : ℕ} (Φ : CPTPMap d₁ d₂) : CPTPMap d₁ d₂ where
  r := Φ.r
  K := fun k => (Φ.K k).map (starRingEnd ℂ)
  trace_preserving := by
    have hc := congrArg (fun M => M.map (starRingEnd ℂ)) Φ.trace_preserving
    have h1 : (1 : Matrix (Fin d₁) (Fin d₁) ℂ).map (starRingEnd ℂ) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1] at hc
    rw [← hc]
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, RCLike.star_def]

lemma exactConvertible_expTranspose_symm {h d : ℕ} {X : Experiment h d}
    (hX : ∀ i : Fin h, (X i).IsHermitian)
    (hconv : ExactConvertible (expTranspose X) X) :
    ExactConvertible X (expTranspose X) := by
  rcases hconv with ⟨Φ, hΦ⟩
  refine ⟨cptpConj Φ, fun i => ?_⟩
  have hT : ∀ M : Matrix (Fin d) (Fin d) ℂ, M.IsHermitian → Mᵀ = M.map (starRingEnd ℂ) := by
    intro M hM; ext r c
    have hij := congrFun (congrFun hM.eq c) r
    simpa [conjTranspose_apply, transpose_apply, RCLike.star_def] using hij.symm
  have hi := congrArg (fun M => M.map (starRingEnd ℂ)) (hΦ i)
  change (Φ.apply ((X i)ᵀ)).map (starRingEnd ℂ) = (X i).map (starRingEnd ℂ) at hi
  change (cptpConj Φ).apply (X i) = (X i)ᵀ
  rw [hT (X i) (hX i), ← hi]
  have hXi_conj : ((X i)ᵀ).map (starRingEnd ℂ) = X i := by
    rw [hT (X i) (hX i)]
    ext a b; simp
  conv_lhs => rw [← hXi_conj]
  dsimp only [CPTPMap.apply, cptpConj]
  ext r c
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    transpose_apply, RCLike.star_def, map_sum, map_mul, Complex.conj_conj]

/-- **Main Unconditional Physical `CPTPMap` vs `PTPMap` Transpose Separation Theorem**:
    For the 3D faithful Gaussian-rational experiment `q13GaussianExp`:
    1. Both `Z` and `Zᵀ` are faithful quantum experiments (`IsFaithfulExperiment`);
    2. `Z` and `Zᵀ` are exactly interconvertible under Positive Trace-Preserving maps
       (`PTPConvertible Z Zᵀ`) and share identical symmetric power traces and half-order Petz
       affinity `9 / 13`;
    3. `directedCircleDualMonotone Zᵀ < 1 < directedCircleDualMonotone Z`;
    4. **NO physical quantum channel (`CPTPMap`) can convert `Z → Zᵀ` NOR `Zᵀ → Z`!** -/
theorem q13_transpose_strict_cptp_obstruction :
    IsFaithfulExperiment q13GaussianExp ∧
    IsFaithfulExperiment (expTranspose q13GaussianExp) ∧
    PTPConvertible q13GaussianExp (expTranspose q13GaussianExp) ∧
    directedCircleDualMonotone (expTranspose q13GaussianExp) < 1 ∧
    1 < directedCircleDualMonotone q13GaussianExp ∧
    ¬ ExactConvertible q13GaussianExp (expTranspose q13GaussianExp) ∧
    ¬ ExactConvertible (expTranspose q13GaussianExp) q13GaussianExp := by
  have hlt := q13Transpose_circleMonotone_lt_one.2
  have hgt := one_lt_q13_circleMonotone.2
  have hno_fwd : ¬ ExactConvertible q13GaussianExp (expTranspose q13GaussianExp) := by
    intro hconv
    have hmono := directedCircleDualMonotone_cptp_mono
      q13GaussianExp_isFaithful.isValid q13GaussianExp_isFaithful.transpose.isValid hconv
    linarith
  have hno_bwd : ¬ ExactConvertible (expTranspose q13GaussianExp) q13GaussianExp := by
    intro hconv_bwd
    exact hno_fwd (exactConvertible_expTranspose_symm
      (fun i => (q13GaussianExp_isFaithful i).1.1) hconv_bwd)
  exact ⟨q13GaussianExp_isFaithful, q13GaussianExp_isFaithful.transpose,
    ptpConvertible_expTranspose q13GaussianExp, hlt, hgt, hno_fwd, hno_bwd⟩

/-! ## 4. Multi-Copy Tensor-Power & Asymptotic Rate Bound (`4498132^1000 > 4414270^977 * 10^161`) -/

/-- **Exact Integer Asymptotic Rate Certificate (`Section 13/C/03 §1`)**:
    `4414270 ^ 977 * 10 ^ 161 < 4498132 ^ 1000`, proved unconditionally via sub-threshold
    exponent decomposition (`1000 = 200 * 5`, `977 = 195 * 5 + 2`, all exponents `≤ 200 < 256`). -/
theorem q13_asymptotic_integer_certificate :
    (4414270 : ℕ) ^ 977 * 10 ^ 161 < 4498132 ^ 1000 := by
  have h977 : (977 : ℕ) = 195 * 5 + 2 := rfl
  have h1000 : (1000 : ℕ) = 200 * 5 := rfl
  rw [h977, h1000, pow_add, pow_mul, pow_mul]
  norm_num

/-- **Logarithmic Rate Bound Theorem (`Section 13/C/03 §1`)**:
    For any readings `gZ ∈ [4498132 / 10^7, 1)` and `gZT ∈ (0, 4414270 / 10^7]`,
    `log gZ / log gZT < 977 / 1000 < 1`! -/
theorem q13_asymptotic_log_ratio_lt_977_div_1000
    {gZ gZT : ℝ}
    (hgZ_lo : (4498132 / 10000000 : ℝ) ≤ gZ) (_hgZ_hi : gZ < 1)
    (hgZT_pos : 0 < gZT) (hgZT_hi : gZT ≤ (4414270 / 10000000 : ℝ)) :
    Real.log gZ / Real.log gZT < 977 / 1000 := by
  have hgZT_lt1 : gZT < 1 := lt_of_le_of_lt hgZT_hi (by norm_num)
  have hlogZT_neg : Real.log gZT < 0 := Real.log_neg hgZT_pos hgZT_lt1
  have hint_real : ((4414270 : ℝ) ^ 977 * (10 : ℝ) ^ 161) < (4498132 : ℝ) ^ 1000 := by
    exact_mod_cast q13_asymptotic_integer_certificate
  let d10 : ℝ := (10 : ℝ) ^ 7
  have hd10_eq : (10000000 : ℝ) = d10 := by dsimp [d10]; norm_num
  have hd10_pos : 0 < d10 := by dsimp [d10]; positivity
  have hfrac_pow : (4414270 / 10000000 : ℝ) ^ 977 < (4498132 / 10000000 : ℝ) ^ 1000 := by
    rw [hd10_eq, div_pow, div_pow, div_lt_div_iff₀ (pow_pos hd10_pos 977) (pow_pos hd10_pos 1000)]
    have h10 : d10 ^ 1000 = (10 : ℝ) ^ 161 * d10 ^ 977 := by
      dsimp [d10]
      rw [← pow_mul, ← pow_mul, ← pow_add]
    rw [h10, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hint_real (pow_pos hd10_pos 977)
  have hg_pow : gZT ^ 977 < gZ ^ 1000 := by
    have h1 : gZT ^ 977 ≤ (4414270 / 10000000 : ℝ) ^ 977 :=
      pow_le_pow_left₀ (le_of_lt hgZT_pos) hgZT_hi 977
    have h2 : (4498132 / 10000000 : ℝ) ^ 1000 ≤ gZ ^ 1000 :=
      pow_le_pow_left₀ (by norm_num) hgZ_lo 1000
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hfrac_pow h2)
  have hlog_pow : Real.log (gZT ^ 977) < Real.log (gZ ^ 1000) :=
    Real.log_lt_log (pow_pos hgZT_pos 977) hg_pow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  rw [div_lt_iff_of_neg hlogZT_neg]
  have hlin : (977 : ℝ) * Real.log gZT < (1000 : ℝ) * Real.log gZ := by
    simpa using hlog_pow
  linarith

/-- **Multi-Copy & Catalytic Tensor-Power Rate Obstruction Theorem (`Section 13/C/03 §1`)**:
    For every directed-circle `GlobalMonotone 2` `M` enclosed in the verified `Section 13/C/03` interval
    `M.val Z ≥ 4498132 / 10^7` and `0 < M.val Zᵀ ≤ 4414270 / 10^7` (with `M.val Z < 1`),
    and for all block sizes `n ≥ 1, m` with `977 / 1000 ≤ m / n` (including all equal-block
    conversions `Z^{⊗ n} → (Zᵀ)^{⊗ n}` for every `n ≥ 1`), BOTH unassisted and arbitrary
    positive-value catalytic conversions are strictly impossible! -/
theorem q13_asymptotic_rate_obstruction
    (M : GlobalMonotone 2)
    (hDomZ : M.Dom q13GaussianExp)
    (hDomZT : M.Dom (expTranspose q13GaussianExp))
    (hgZ_lo : (4498132 / 10000000 : ℝ) ≤ M.val q13GaussianExp)
    (hgZ_hi : M.val q13GaussianExp < 1)
    (hgZT_pos : 0 < M.val (expTranspose q13GaussianExp))
    (hgZT_hi : M.val (expTranspose q13GaussianExp) ≤ (4414270 / 10000000 : ℝ)) :
    Real.log (M.val q13GaussianExp) / Real.log (M.val (expTranspose q13GaussianExp)) < 977 / 1000 ∧
    (∀ {n m : ℕ}, 0 < n → (977 / 1000 : ℝ) ≤ (m : ℝ) / (n : ℝ) →
      ¬ ExactConvertible
          (expTensorPow q13GaussianExp n)
          (expTensorPow (expTranspose q13GaussianExp) m) ∧
      ∀ {d_c : ℕ} (C : Experiment 2 d_c), M.Dom C → 0 < M.val C →
        ¬ CatalyticConvertibleWith
            (expTensorPow q13GaussianExp n)
            (expTensorPow (expTranspose q13GaussianExp) m) C) := by
  have hratio := q13_asymptotic_log_ratio_lt_977_div_1000 hgZ_lo hgZ_hi hgZT_pos hgZT_hi
  have hYX : M.val (expTranspose q13GaussianExp) < M.val q13GaussianExp :=
    lt_of_le_of_lt hgZT_hi (lt_of_lt_of_le (by norm_num) hgZ_lo)
  refine ⟨hratio, ?_⟩
  intro n m hn hmn
  have hrate : Real.log (M.val q13GaussianExp) / Real.log (M.val (expTranspose q13GaussianExp)) <
      (m : ℝ) / (n : ℝ) := lt_of_lt_of_le hratio hmn
  exact ⟨M.rate_obstruction_exact hDomZ hDomZT hgZT_pos hYX hgZ_hi hn hrate,
    fun C hDomC hC_pos =>
      M.rate_obstruction_catalytic hDomZ hDomZT hDomC hC_pos hgZT_pos hYX hgZ_hi hn hrate⟩

end QuantumUnified.CircleTranspose
