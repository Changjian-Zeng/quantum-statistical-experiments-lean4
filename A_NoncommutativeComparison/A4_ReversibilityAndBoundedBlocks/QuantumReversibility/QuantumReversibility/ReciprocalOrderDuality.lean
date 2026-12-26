module

public import QuantumReversibility.ReversibilityRateLock
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Multiset.Bind

/-!
# Full-Spectrum Reciprocal-Order Duality and Petz Block Pullback Matrix Inequalities

This module formalizes the second operator-algebraic pillar of the unified theory of
finite-dimensional quantum statistical experiments:

1. **Positive-Definite Matrix Involution `τ(P, Q) = (P, P^{1/2} Q^{-1} P^{1/2})`**:
   - Strict positive definiteness and Hermiticity of `R(P, Q) = P^{1/2} Q^{-1} P^{1/2}`;
   - Exact involution identity `R(P, R(P, Q)) = Q` and `τ(τ(P, Q)) = (P, Q)`;
   - Exact scalar homogeneity `R(a P, b Q) = (a / b) R(P, Q)` (and squared-amplitude scaling
     `R(a² P, b Q) = (a² / b) R(P, Q)`);
   - Direct-sum (`fromBlocks` and `⊕ₘ`) and Kronecker tensor-product (`⊗ₘ`) compatibility.
2. **Full-Spectrum Order-`d` Spectral Tests (`OrderSpectralTest d`) & Reciprocal-Order Duality
   `𝒥_d : Δ_d ↔ Δ_{1/d}`**:
   - Positive-root multiset `x_φ(P, Q)` with exterior-power generating polynomial
     `∏_{i=1}^D (1 + x_i z)` whose roots are `-1 / x_i` and linear coefficient is `φ(P, Q)`;
   - Exact scalar order transformation `(a^d (a / b)^{1 - d})^{1 / d} = a^{1 / d} b^{1 - 1 / d}`;
   - Direct-sum additivity, tensor-product multiplicativity, and exact bidirectional involution
     `𝒥_{1/d}(𝒥_d φ) = φ`.
3. **Petz Block Pullback Matrix Inequality (`petzPullback_recovery_and_inversion_bound`)**:
   - Trace bound `Re Tr(Q^{1/2} L*((Q')⁻¹) Q^{1/2}) ≤ dim H'` from `L(Q) ≤ Q'`;
   - Spectral multiplicity-to-operator bound `M ≤ (b_μ / a_λ) I` on symmetric isotypic spaces
     where every nonzero eigenvalue has multiplicity at least `a_λ > 0` and trace at most `b_μ`;
   - Exact first-row recovery `∑_μ S_μ(P'_μ) = P` (plus sub-unital bound and instrument trace
     preservation) and second-row sandwich upper bound `S(R(P', Q')) ≤ (b_μ / a_λ) R(P, Q)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace QuantumReversibility

open Matrix BigOperators Polynomial
open scoped ComplexConjugate ComplexOrder MatrixOrder

/-! ## 1. Positive-Definite Matrix Involution `τ(P, Q) = (P, P^{1/2} Q^{-1} P^{1/2})` -/

/-- The geometric-inversion sandwich operator `R(P, Q) = P^{1/2} Q^{-1} P^{1/2}`. -/
def involutionR {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  CFC.sqrt P * Q⁻¹ * CFC.sqrt P

/-- The matrix-pair involution `τ(P, Q) = (P, R(P, Q))`. -/
def tauPair {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℂ) : Matrix n n ℂ × Matrix n n ℂ :=
  (P, involutionR P Q)

lemma posDef_cfc_sqrt_gen {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) :
    (CFC.sqrt P).PosDef := by
  have hpsd : (CFC.sqrt P).PosSemidef := (CFC.sqrt_nonneg P).posSemidef
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt P) :=
    isUnit_of_mul_isUnit_left (hsq.symm ▸ hP.isUnit)
  exact hpsd.posDef_iff_isUnit.mpr hunit

lemma isHermitian_cfc_sqrt_gen {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) :
    (CFC.sqrt P).IsHermitian :=
  (CFC.sqrt_nonneg P).posSemidef.isHermitian

lemma cfc_sqrt_inv_mul_inv_gen {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) :
    (CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹ = P⁻¹ := by
  have hS : (CFC.sqrt P).PosDef := posDef_cfc_sqrt_gen hP
  have hdet : IsUnit (CFC.sqrt P).det := (isUnit_iff_isUnit_det _).mp hS.isUnit
  have hsq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  symm
  apply Matrix.inv_eq_right_inv
  calc P * ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹)
    _ = (CFC.sqrt P * CFC.sqrt P) * ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹) :=
      congrArg (fun M => M * ((CFC.sqrt P)⁻¹ * (CFC.sqrt P)⁻¹)) hsq.symm
    _ = CFC.sqrt P * (CFC.sqrt P * (CFC.sqrt P)⁻¹) * (CFC.sqrt P)⁻¹ := by
      simp [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]

/-- `R(P, Q)` is strictly positive definite and Hermitian whenever `P` and `Q` are positive definite. -/
theorem involutionR_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (involutionR P Q).PosDef ∧ (involutionR P Q).IsHermitian := by
  have hS : (CFC.sqrt P).PosDef := posDef_cfc_sqrt_gen hP
  have hpd : (involutionR P Q).PosDef := by
    unfold involutionR
    have hconj : CFC.sqrt P * Q⁻¹ * CFC.sqrt P = CFC.sqrt P * Q⁻¹ * star (CFC.sqrt P) := by
      rw [star_eq_conjTranspose, hS.isHermitian.eq]
    rw [hconj]
    exact hS.isUnit.posDef_star_right_conjugate_iff.mpr hQ.inv
  exact ⟨hpd, hpd.isHermitian⟩

/-- Explicit inverse formula `(R(P, Q))⁻¹ = P^{-1/2} Q P^{-1/2}`. -/
lemma involutionR_inv {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (involutionR P Q)⁻¹ = (CFC.sqrt P)⁻¹ * Q * (CFC.sqrt P)⁻¹ := by
  let S := CFC.sqrt P
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt_gen hP).isUnit
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det _).mp hQ.isUnit
  apply Matrix.inv_eq_right_inv
  unfold involutionR
  change (S * Q⁻¹ * S) * (S⁻¹ * Q * S⁻¹) = 1
  calc (S * Q⁻¹ * S) * (S⁻¹ * Q * S⁻¹)
    _ = S * Q⁻¹ * (S * S⁻¹) * Q * S⁻¹ := by simp [Matrix.mul_assoc]
    _ = S * (Q⁻¹ * Q) * S⁻¹ := by
      rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.nonsing_inv_mul Q hQ_det, Matrix.mul_one, Matrix.mul_nonsing_inv S hS_det]

/-- **Exact Matrix Involution Theorem**: `R(P, R(P, Q)) = Q` for all positive definite `P, Q`. -/
theorem involutionR_involutive {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    involutionR P (involutionR P Q) = Q := by
  let S := CFC.sqrt P
  have hS_det : IsUnit S.det := (isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt_gen hP).isUnit
  change S * (involutionR P Q)⁻¹ * S = Q
  rw [involutionR_inv hP hQ]
  change S * (S⁻¹ * Q * S⁻¹) * S = Q
  calc S * (S⁻¹ * Q * S⁻¹) * S
    _ = (S * S⁻¹) * Q * (S⁻¹ * S) := by simp [Matrix.mul_assoc]
    _ = Q := by
      rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det,
        Matrix.one_mul, Matrix.mul_one]

/-- **Exact Pair Involution Theorem**: `τ(τ(P, Q)) = (P, Q)`. -/
theorem tauPair_involutive {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    tauPair (tauPair P Q).1 (tauPair P Q).2 = (P, Q) := by
  unfold tauPair
  dsimp only
  rw [involutionR_involutive hP hQ]

@[simp]
lemma involutionR_one_one (n : Type*) [Fintype n] [DecidableEq n] :
    involutionR (1 : Matrix n n ℂ) (1 : Matrix n n ℂ) = 1 := by
  have h1 : CFC.sqrt (1 : Matrix n n ℂ) = 1 := by
    apply CFC.sqrt_unique
    · exact Matrix.mul_one 1
    · exact Matrix.PosSemidef.one.nonneg
  have hinv1 : (1 : Matrix n n ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  unfold involutionR
  rw [h1, hinv1, Matrix.mul_one, Matrix.mul_one]

/-! ### Scalar Homogeneity, Direct-Sum Compatibility, and Tensor Compatibility of `τ` -/

lemma posDef_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) {a : ℝ} (ha : 0 < a) :
    ((a : ℂ) • P).PosDef := by
  have heq : ((a : ℂ) • P) = (a • P) := (Complex.coe_smul a P).symm
  rw [heq]
  exact hP.smul ha

lemma posSemidef_smul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    ((a : ℂ) • P).PosSemidef := by
  have heq : ((a : ℂ) • P) = (a • P) := (Complex.coe_smul a P).symm
  rw [heq]
  exact hP.smul ha

lemma cfc_sqrt_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.PosDef) {a : ℝ} (ha : 0 < a) :
    CFC.sqrt ((a : ℂ) • P) = (Real.sqrt a : ℂ) • CFC.sqrt P := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt ha), CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  · exact (posSemidef_smul_nonneg (CFC.sqrt_nonneg P).posSemidef (Real.sqrt_nonneg a)).nonneg

lemma inv_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : Q.PosDef) {b : ℝ} (hb : 0 < b) :
    ((b : ℂ) • Q)⁻¹ = ((b⁻¹ : ℝ) : ℂ) • Q⁻¹ := by
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det _).mp hQ.isUnit
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ne_of_gt hb), Complex.ofReal_one, one_smul,
    Matrix.mul_nonsing_inv Q hQ_det]

/-- **Scalar Homogeneity Law of `R` and `τ`**:
    For `a, b > 0`, `R(a P, b Q) = (a / b) R(P, Q)` and `τ(a P, b Q) = (a P, (a / b) R(P, Q))`. -/
theorem involutionR_smul {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    involutionR ((a : ℂ) • P) ((b : ℂ) • Q) = ((a / b : ℝ) : ℂ) • involutionR P Q := by
  unfold involutionR
  rw [cfc_sqrt_smul_pos hP ha, inv_smul_pos hQ hb]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  calc Real.sqrt a * (b⁻¹ * Real.sqrt a)
    _ = (Real.sqrt a * Real.sqrt a) * b⁻¹ := by ring
    _ = a / b := by rw [Real.mul_self_sqrt (le_of_lt ha), div_eq_mul_inv]

theorem tauPair_smul {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tauPair ((a : ℂ) • P) ((b : ℂ) • Q) =
      ((a : ℂ) • P, ((a / b : ℝ) : ℂ) • involutionR P Q) := by
  unfold tauPair
  rw [involutionR_smul hP hQ ha hb]

/-- Squared-amplitude scaling corollary: `τ(a² P, b Q) = (a² P, (a² / b) R(P, Q))` for `a, b > 0`. -/
theorem tauPair_smul_sq {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tauPair (((a ^ 2 : ℝ) : ℂ) • P) ((b : ℂ) • Q) =
      (((a ^ 2 : ℝ) : ℂ) • P, ((a ^ 2 / b : ℝ) : ℂ) • involutionR P Q) :=
  tauPair_smul hP hQ (sq_pos_of_pos ha) hb

/-- Direct-sum block positivity on `n₁ ⊕ n₂`. -/
lemma posSemidef_fromBlocks_zero {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {A₁ : Matrix n₁ n₁ ℂ} {A₂ : Matrix n₂ n₂ ℂ}
    (h₁ : A₁.PosSemidef) (h₂ : A₂.PosSemidef) :
    (Matrix.fromBlocks A₁ 0 0 A₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · simp [IsHermitian, fromBlocks_conjTranspose, h₁.isHermitian.eq, h₂.isHermitian.eq]
  · let x₁ : n₁ → ℂ := x ∘ Sum.inl
    let x₂ : n₂ → ℂ := x ∘ Sum.inr
    have hsplit : star x ⬝ᵥ (Matrix.fromBlocks A₁ 0 0 A₂ *ᵥ x) =
        star x₁ ⬝ᵥ (A₁ *ᵥ x₁) + star x₂ ⬝ᵥ (A₂ *ᵥ x₂) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, x₁, x₂]
    rw [hsplit]
    exact add_nonneg
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁ |>.2 x₁)
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂ |>.2 x₂)

lemma posDef_fromBlocks_zero {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {P₁ : Matrix n₁ n₁ ℂ} {P₂ : Matrix n₂ n₂ ℂ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    (Matrix.fromBlocks P₁ 0 0 P₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => ?_)
  · simp [IsHermitian, fromBlocks_conjTranspose, h₁.isHermitian.eq, h₂.isHermitian.eq]
  · let x₁ : n₁ → ℂ := x ∘ Sum.inl
    let x₂ : n₂ → ℂ := x ∘ Sum.inr
    have hsplit : star x ⬝ᵥ (Matrix.fromBlocks P₁ 0 0 P₂ *ᵥ x) =
        star x₁ ⬝ᵥ (P₁ *ᵥ x₁) + star x₂ ⬝ᵥ (P₂ *ᵥ x₂) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, x₁, x₂]
    rw [hsplit]
    have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx
      ext (i | j)
      · exact congrFun hboth.1 i
      · exact congrFun hboth.2 j
    rcases hne with hx₁ | hx₂
    · exact add_pos_of_pos_of_nonneg (h₁.dotProduct_mulVec_pos hx₁)
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂.posSemidef |>.2 x₂)
    · exact add_pos_of_nonneg_of_pos
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁.posSemidef |>.2 x₁)
        (h₂.dotProduct_mulVec_pos hx₂)

lemma cfc_sqrt_fromBlocks_zero {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {P₁ : Matrix n₁ n₁ ℂ} {P₂ : Matrix n₂ n₂ ℂ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    CFC.sqrt (Matrix.fromBlocks P₁ 0 0 P₂) =
      Matrix.fromBlocks (CFC.sqrt P₁) 0 0 (CFC.sqrt P₂) := by
  apply CFC.sqrt_unique
  · rw [Matrix.fromBlocks_multiply]
    simp [CFC.sqrt_mul_sqrt_self P₁ h₁.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self P₂ h₂.posSemidef.nonneg]
  · exact (posSemidef_fromBlocks_zero
      (CFC.sqrt_nonneg P₁).posSemidef (CFC.sqrt_nonneg P₂).posSemidef).nonneg

lemma inv_fromBlocks_zero {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {Q₁ : Matrix n₁ n₁ ℂ} {Q₂ : Matrix n₂ n₂ ℂ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    (Matrix.fromBlocks Q₁ 0 0 Q₂)⁻¹ = Matrix.fromBlocks Q₁⁻¹ 0 0 Q₂⁻¹ := by
  have hd₁ : IsUnit Q₁.det := (isUnit_iff_isUnit_det _).mp h₁.isUnit
  have hd₂ : IsUnit Q₂.det := (isUnit_iff_isUnit_det _).mp h₂.isUnit
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv Q₁ hd₁, Matrix.mul_nonsing_inv Q₂ hd₂, Matrix.fromBlocks_one]

/-- **Direct-Sum Compatibility Law of `R` (Block Form)**:
    `R(P₁ ⊕ P₂, Q₁ ⊕ Q₂) = R(P₁, Q₁) ⊕ R(P₂, Q₂)`. -/
theorem involutionR_fromBlocks_zero {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {P₁ Q₁ : Matrix n₁ n₁ ℂ} {P₂ Q₂ : Matrix n₂ n₂ ℂ}
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef) :
    involutionR (Matrix.fromBlocks P₁ 0 0 P₂) (Matrix.fromBlocks Q₁ 0 0 Q₂) =
      Matrix.fromBlocks (involutionR P₁ Q₁) 0 0 (involutionR P₂ Q₂) := by
  unfold involutionR
  rw [cfc_sqrt_fromBlocks_zero hP₁ hP₂, inv_fromBlocks_zero hQ₁ hQ₂,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- Flattened direct sum `A₁ ⊕ₘ A₂` on `Fin (D₁ + D₂)` via `finSumFinEquiv`. -/
def matDirectSum {D₁ D₂ : ℕ}
    (A₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (A₂ : Matrix (Fin D₂) (Fin D₂) ℂ) :
    Matrix (Fin (D₁ + D₂)) (Fin (D₁ + D₂)) ℂ :=
  (Matrix.fromBlocks A₁ 0 0 A₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

infixl:65 " ⊕ₘ " => matDirectSum

lemma matDirectSum_mul {D₁ D₂ : ℕ}
    (A₁ B₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (A₂ B₂ : Matrix (Fin D₂) (Fin D₂) ℂ) :
    (A₁ ⊕ₘ A₂) * (B₁ ⊕ₘ B₂) = (A₁ * B₁) ⊕ₘ (A₂ * B₂) := by
  unfold matDirectSum
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma matDirectSum_one (D₁ D₂ : ℕ) :
    (1 : Matrix (Fin D₁) (Fin D₁) ℂ) ⊕ₘ (1 : Matrix (Fin D₂) (Fin D₂) ℂ) = 1 := by
  unfold matDirectSum
  rw [Matrix.fromBlocks_one]
  ext i j
  simp [Matrix.one_apply]

lemma posSemidef_matDirectSum {D₁ D₂ : ℕ}
    {A₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {A₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (h₁ : A₁.PosSemidef) (h₂ : A₂.PosSemidef) :
    (A₁ ⊕ₘ A₂).PosSemidef :=
  (posSemidef_fromBlocks_zero h₁ h₂).submatrix _

lemma posDef_matDirectSum {D₁ D₂ : ℕ}
    {P₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {P₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    (P₁ ⊕ₘ P₂).PosDef :=
  (posDef_fromBlocks_zero h₁ h₂).submatrix finSumFinEquiv.symm.injective

lemma cfc_sqrt_matDirectSum {D₁ D₂ : ℕ}
    {P₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {P₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    CFC.sqrt (P₁ ⊕ₘ P₂) = CFC.sqrt P₁ ⊕ₘ CFC.sqrt P₂ := by
  apply CFC.sqrt_unique
  · rw [matDirectSum_mul,
      CFC.sqrt_mul_sqrt_self P₁ h₁.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self P₂ h₂.posSemidef.nonneg]
  · exact (posSemidef_matDirectSum
      (CFC.sqrt_nonneg P₁).posSemidef (CFC.sqrt_nonneg P₂).posSemidef).nonneg

lemma inv_matDirectSum {D₁ D₂ : ℕ}
    {Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    (Q₁ ⊕ₘ Q₂)⁻¹ = Q₁⁻¹ ⊕ₘ Q₂⁻¹ := by
  have hd₁ : IsUnit Q₁.det := (isUnit_iff_isUnit_det _).mp h₁.isUnit
  have hd₂ : IsUnit Q₂.det := (isUnit_iff_isUnit_det _).mp h₂.isUnit
  apply Matrix.inv_eq_right_inv
  rw [matDirectSum_mul, Matrix.mul_nonsing_inv Q₁ hd₁, Matrix.mul_nonsing_inv Q₂ hd₂,
    matDirectSum_one]

/-- **Direct-Sum Compatibility Law of `R` on `Fin (D₁ + D₂)`**:
    `R(P₁ ⊕ₘ P₂, Q₁ ⊕ₘ Q₂) = R(P₁, Q₁) ⊕ₘ R(P₂, Q₂)`. -/
theorem involutionR_matDirectSum {D₁ D₂ : ℕ}
    {P₁ Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {P₂ Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef) :
    involutionR (P₁ ⊕ₘ P₂) (Q₁ ⊕ₘ Q₂) = involutionR P₁ Q₁ ⊕ₘ involutionR P₂ Q₂ := by
  unfold involutionR
  rw [cfc_sqrt_matDirectSum hP₁ hP₂, inv_matDirectSum hQ₁ hQ₂,
    matDirectSum_mul, matDirectSum_mul]

lemma posSemidef_matTensor {D₁ D₂ : ℕ}
    {A₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {A₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (h₁ : A₁.PosSemidef) (h₂ : A₂.PosSemidef) :
    (A₁ ⊗ₘ A₂).PosSemidef :=
  isPSD_iff_posSemidef.mp ((isPSD_iff_posSemidef.mpr h₁).matTensor (isPSD_iff_posSemidef.mpr h₂))

lemma posDef_matTensor {D₁ D₂ : ℕ}
    {P₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {P₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    (P₁ ⊗ₘ P₂).PosDef :=
  isPD_iff_posDef.mp ((isPD_iff_posDef.mpr h₁).matTensor (isPD_iff_posDef.mpr h₂))

lemma cfc_sqrt_matTensor {D₁ D₂ : ℕ}
    {P₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {P₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) :
    CFC.sqrt (P₁ ⊗ₘ P₂) = CFC.sqrt P₁ ⊗ₘ CFC.sqrt P₂ := by
  apply CFC.sqrt_unique
  · rw [matTensor_mul,
      CFC.sqrt_mul_sqrt_self P₁ h₁.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self P₂ h₂.posSemidef.nonneg]
  · exact (posSemidef_matTensor
      (CFC.sqrt_nonneg P₁).posSemidef (CFC.sqrt_nonneg P₂).posSemidef).nonneg

/-- **Tensor-Product Compatibility Law of `R` on `Fin (D₁ * D₂)`**:
    `R(P₁ ⊗ₘ P₂, Q₁ ⊗ₘ Q₂) = R(P₁, Q₁) ⊗ₘ R(P₂, Q₂)`. -/
theorem involutionR_matTensor {D₁ D₂ : ℕ}
    {P₁ Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ} {P₂ Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ}
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef) :
    involutionR (P₁ ⊗ₘ P₂) (Q₁ ⊗ₘ Q₂) = involutionR P₁ Q₁ ⊗ₘ involutionR P₂ Q₂ := by
  unfold involutionR
  rw [cfc_sqrt_matTensor hP₁ hP₂, matTensor_inv hQ₁ hQ₂,
    matTensor_mul, matTensor_mul]

/-! ## 2. Full-Spectrum Order-`d` Tests `Δ_d` and Reciprocal-Order Duality `𝒥_d : Δ_d ↔ Δ_{1/d}` -/

/-- Pairwise product multiset `{x * y | x ∈ s₁, y ∈ s₂}` corresponding to tensor-product spectra. -/
def multisetPairMul (s₁ s₂ : Multiset ℝ) : Multiset ℝ :=
  s₁.bind (fun x => s₂.map (fun y => x * y))

lemma multisetPairMul_card (s₁ s₂ : Multiset ℝ) :
    (multisetPairMul s₁ s₂).card = s₁.card * s₂.card := by
  induction s₁ using Multiset.induction_on with
  | empty => simp [multisetPairMul]
  | @cons a s _ =>
    simp [multisetPairMul, Nat.succ_mul, Nat.add_comm]

lemma multisetPairMul_sum (s₁ s₂ : Multiset ℝ) :
    (multisetPairMul s₁ s₂).sum = s₁.sum * s₂.sum := by
  have hmap : ∀ (a : ℝ) (t : Multiset ℝ), (t.map (fun y => a * y)).sum = a * t.sum := by
    intro a t
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons b t iht => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, iht, mul_add]
  induction s₁ using Multiset.induction_on with
  | empty => simp [multisetPairMul]
  | @cons a s ih =>
    unfold multisetPairMul at ih ⊢
    rw [Multiset.cons_bind, Multiset.sum_add, hmap a s₂, ih, Multiset.sum_cons, add_mul]

lemma multisetPairMul_pos {s₁ s₂ : Multiset ℝ}
    (h₁ : ∀ x ∈ s₁, 0 < x) (h₂ : ∀ y ∈ s₂, 0 < y) :
    ∀ z ∈ multisetPairMul s₁ s₂, 0 < z := by
  intro z hz
  unfold multisetPairMul at hz
  rw [Multiset.mem_bind] at hz
  rcases hz with ⟨x, hx, hz_map⟩
  rw [Multiset.mem_map] at hz_map
  rcases hz_map with ⟨y, hy, rfl⟩
  exact mul_pos (h₁ x hx) (h₂ y hy)

lemma multisetPairMul_map_rpow {s₁ s₂ : Multiset ℝ}
    (h₁ : ∀ x ∈ s₁, 0 < x) (h₂ : ∀ y ∈ s₂, 0 < y) (p : ℝ) :
    (multisetPairMul s₁ s₂).map (fun z => z ^ p) =
      multisetPairMul (s₁.map (fun x => x ^ p)) (s₂.map (fun y => y ^ p)) := by
  unfold multisetPairMul
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr (fun x hx => ?_)
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl (fun y hy => ?_)
  exact Real.mul_rpow (le_of_lt (h₁ x hx)) (le_of_lt (h₂ y hy))

/-- Exterior-power generating polynomial `∏_{x ∈ s} (1 + x z)` of a positive-root spectrum `s`. -/
def extGenPoly (s : Multiset ℝ) : Polynomial ℝ :=
  (s.map (fun x => 1 + Polynomial.C x * Polynomial.X)).prod

lemma extGenPoly_add (s₁ s₂ : Multiset ℝ) :
    extGenPoly (s₁ + s₂) = extGenPoly s₁ * extGenPoly s₂ := by
  unfold extGenPoly
  rw [Multiset.map_add, Multiset.prod_add]

lemma extGenPoly_coeff_zero (s : Multiset ℝ) :
    (extGenPoly s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [extGenPoly]
  | @cons a t ih =>
    unfold extGenPoly at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_zero, ih]
    simp

/-- The linear `z^1` coefficient of `∏_{i=1}^D (1 + x_i z)` equals the test value `∑_{i=1}^D x_i`. -/
theorem extGenPoly_coeff_one (s : Multiset ℝ) :
    (extGenPoly s).coeff 1 = s.sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [extGenPoly, Polynomial.coeff_one]
  | @cons a t ih =>
    have h0 := extGenPoly_coeff_zero t
    unfold extGenPoly at h0 ih ⊢
    set P := (t.map (fun x => 1 + Polynomial.C x * Polynomial.X)).prod
    rw [Multiset.map_cons, Multiset.prod_cons]
    have hexp : (1 + Polynomial.C a * Polynomial.X) * P =
        P + (P * Polynomial.X) * Polynomial.C a := by ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X,
      ih, h0, Multiset.sum_cons]
    ring

/-- Each positive spectral root `x ∈ s` determines a polynomial root `z = -1 / x` of `extGenPoly s`. -/
theorem extGenPoly_eval_neg_inv_eq_zero {s : Multiset ℝ} {x : ℝ}
    (hx_mem : x ∈ s) (hx_pos : 0 < x) :
    (extGenPoly s).eval (-x⁻¹) = 0 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx_mem
  unfold extGenPoly
  rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul]
  have hfactor : (1 + Polynomial.C x * Polynomial.X).eval (-x⁻¹) = 0 := by
    simp [mul_inv_cancel₀ (ne_of_gt hx_pos)]
  rw [hfactor, zero_mul]

/-- An order-`d` full-spectrum functional `φ ∈ Δ_d` assigning to every `D`-dimensional positive
    definite pair `(P, Q)` its `D`-element positive-root multiset `x_φ(P, Q)` (whose exterior-power
    generating polynomial is `∏_{x ∈ x_φ(P,Q)} (1 + x z)` and whose test reading is `∑ x_i`),
    satisfying order-`d` scalar homogeneity `a^d b^{1-d}`, direct-sum spectrum concatenation,
    and tensor-product pairwise spectrum multiplication. -/
@[ext]
structure OrderSpectralTest (d : ℝ) where
  spec : ∀ {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ), P.PosDef → Q.PosDef → Multiset ℝ
  spec_card : ∀ {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef),
    (spec P Q hP hQ).card = D
  spec_pos : ∀ {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef),
    ∀ x ∈ spec P Q hP hQ, 0 < x
  spec_scalar : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b),
    spec ((a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ((b : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (posDef_smul_pos Matrix.PosDef.one ha) (posDef_smul_pos Matrix.PosDef.one hb) =
      {a ^ d * b ^ (1 - d)}
  spec_directSum : ∀ {D₁ D₂ : ℕ}
    (P₁ Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (P₂ Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef),
    spec (P₁ ⊕ₘ P₂) (Q₁ ⊕ₘ Q₂)
      (posDef_matDirectSum hP₁ hP₂) (posDef_matDirectSum hQ₁ hQ₂) =
      spec P₁ Q₁ hP₁ hQ₁ + spec P₂ Q₂ hP₂ hQ₂
  spec_tensor : ∀ {D₁ D₂ : ℕ}
    (P₁ Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (P₂ Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef),
    spec (P₁ ⊗ₘ P₂) (Q₁ ⊗ₘ Q₂)
      (posDef_matTensor hP₁ hP₂) (posDef_matTensor hQ₁ hQ₂) =
      multisetPairMul (spec P₁ Q₁ hP₁ hQ₁) (spec P₂ Q₂ hP₂ hQ₂)

/-- Scalar evaluation `φ(P, Q) = ∑_{i=1}^D x_{φ, i}(P, Q)` of an order-`d` spectral test. -/
def OrderSpectralTest.val {d : ℝ} (φ : OrderSpectralTest d)
    {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef) : ℝ :=
  (φ.spec P Q hP hQ).sum

lemma OrderSpectralTest.val_eq_extGenPoly_coeff_one {d : ℝ} (φ : OrderSpectralTest d)
    {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef) :
    φ.val P Q hP hQ = (extGenPoly (φ.spec P Q hP hQ)).coeff 1 :=
  (extGenPoly_coeff_one _).symm

lemma OrderSpectralTest.val_scalar {d : ℝ} (φ : OrderSpectralTest d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    φ.val ((a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ((b : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (posDef_smul_pos Matrix.PosDef.one ha) (posDef_smul_pos Matrix.PosDef.one hb) =
      a ^ d * b ^ (1 - d) := by
  unfold OrderSpectralTest.val
  rw [φ.spec_scalar ha hb, Multiset.sum_singleton]

lemma OrderSpectralTest.val_directSum {d : ℝ} (φ : OrderSpectralTest d)
    {D₁ D₂ : ℕ} (P₁ Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (P₂ Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef) :
    φ.val (P₁ ⊕ₘ P₂) (Q₁ ⊕ₘ Q₂)
      (posDef_matDirectSum hP₁ hP₂) (posDef_matDirectSum hQ₁ hQ₂) =
      φ.val P₁ Q₁ hP₁ hQ₁ + φ.val P₂ Q₂ hP₂ hQ₂ := by
  unfold OrderSpectralTest.val
  rw [φ.spec_directSum, Multiset.sum_add]

lemma OrderSpectralTest.val_tensor {d : ℝ} (φ : OrderSpectralTest d)
    {D₁ D₂ : ℕ} (P₁ Q₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (P₂ Q₂ : Matrix (Fin D₂) (Fin D₂) ℂ)
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef) :
    φ.val (P₁ ⊗ₘ P₂) (Q₁ ⊗ₘ Q₂)
      (posDef_matTensor hP₁ hP₂) (posDef_matTensor hQ₁ hQ₂) =
      φ.val P₁ Q₁ hP₁ hQ₁ * φ.val P₂ Q₂ hP₂ hQ₂ := by
  unfold OrderSpectralTest.val
  rw [φ.spec_tensor, multisetPairMul_sum]

/-- **Exact Scalar Order Transformation Identity**:
    `(a^d * (a / b)^{1 - d})^{1 / d} = a^{1 / d} * b^{1 - 1 / d}` for all `a, b > 0` and `d ≠ 0`. -/
theorem reciprocal_scalar_order_identity {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : d ≠ 0) :
    (a ^ d * (a / b) ^ (1 - d)) ^ (1 / d) = a ^ (1 / d) * b ^ (1 - 1 / d) := by
  have hab_pos : 0 < a / b := div_pos ha hb
  have had_nn : 0 ≤ a ^ d := le_of_lt (Real.rpow_pos_of_pos ha d)
  have habd_nn : 0 ≤ (a / b) ^ (1 - d) := le_of_lt (Real.rpow_pos_of_pos hab_pos (1 - d))
  rw [Real.mul_rpow had_nn habd_nn, ← Real.rpow_mul (le_of_lt ha),
    ← Real.rpow_mul (le_of_lt hab_pos)]
  have he1 : d * (1 / d) = 1 := mul_one_div_cancel hd
  have he2 : (1 - d) * (1 / d) = 1 / d - 1 := by field_simp [hd]
  rw [he1, he2, Real.rpow_one, Real.div_rpow (le_of_lt ha) (le_of_lt hb) (1 / d - 1),
    div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hb), ← mul_assoc]
  have ha_comb : a * a ^ (1 / d - 1) = a ^ (1 / d) := by
    nth_rw 1 [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    congr 1; ring
  have hb_comb : -(1 / d - 1) = 1 - 1 / d := by ring
  rw [ha_comb, hb_comb]

/-- **Reciprocal-Order Duality Transform `𝒥_d : Δ_d → Δ_{1/d}`**:
    Maps an order-`d` spectral test `φ` (`d > 0`) to the order-`1/d` spectral test with spectrum
    `x_{𝒥_d φ}(P, Q) = {x^{1/d} | x ∈ x_φ(P, R(P, Q))}` and value
    `(𝒥_d φ)(P, Q) = ∑_{i=1}^D x_{φ, i}(τ(P, Q))^{1/d}`. -/
def reciprocalOrderDual {d : ℝ} (hd : 0 < d)
    (φ : OrderSpectralTest d) : OrderSpectralTest (1 / d) where
  spec := fun P Q hP hQ =>
    (φ.spec P (involutionR P Q) hP (involutionR_posDef hP hQ).1).map (fun x => x ^ (1 / d))
  spec_card := fun P Q hP hQ => by
    rw [Multiset.card_map, φ.spec_card]
  spec_pos := fun P Q hP hQ y hy => by
    rw [Multiset.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact Real.rpow_pos_of_pos (φ.spec_pos P (involutionR P Q) hP _ x hx) (1 / d)
  spec_scalar := fun {a b} ha hb => by
    have hR : involutionR ((a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        ((b : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        ((a / b : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [involutionR_smul Matrix.PosDef.one Matrix.PosDef.one ha hb, involutionR_one_one]
    have hspec_eq :
        φ.spec ((a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          (involutionR ((a : ℂ) • 1) ((b : ℂ) • 1))
          (posDef_smul_pos Matrix.PosDef.one ha)
          (involutionR_posDef (posDef_smul_pos Matrix.PosDef.one ha)
            (posDef_smul_pos Matrix.PosDef.one hb)).1 =
        {a ^ d * (a / b) ^ (1 - d)} := by
      -- Proof-irrelevant rewrite along hR
      have hgeneral : ∀ (M : Matrix (Fin 1) (Fin 1) ℂ) (hM : M.PosDef),
          M = ((a / b : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) →
          φ.spec ((a : ℂ) • 1) M (posDef_smul_pos Matrix.PosDef.one ha) hM =
            {a ^ d * (a / b) ^ (1 - d)} := by
        rintro _ hM rfl
        exact φ.spec_scalar ha (div_pos ha hb)
      exact hgeneral _ _ hR
    rw [hspec_eq, Multiset.map_singleton,
      reciprocal_scalar_order_identity ha hb (ne_of_gt hd)]
  spec_directSum := fun P₁ Q₁ P₂ Q₂ hP₁ hQ₁ hP₂ hQ₂ => by
    have hR := involutionR_matDirectSum hP₁ hQ₁ hP₂ hQ₂
    have hspec_eq :
        φ.spec (P₁ ⊕ₘ P₂) (involutionR (P₁ ⊕ₘ P₂) (Q₁ ⊕ₘ Q₂))
          (posDef_matDirectSum hP₁ hP₂)
          (involutionR_posDef (posDef_matDirectSum hP₁ hP₂) (posDef_matDirectSum hQ₁ hQ₂)).1 =
        φ.spec P₁ (involutionR P₁ Q₁) hP₁ (involutionR_posDef hP₁ hQ₁).1 +
        φ.spec P₂ (involutionR P₂ Q₂) hP₂ (involutionR_posDef hP₂ hQ₂).1 := by
      have hgen : ∀ (M : Matrix (Fin _) (Fin _) ℂ) (hM : M.PosDef),
          M = involutionR P₁ Q₁ ⊕ₘ involutionR P₂ Q₂ →
          φ.spec (P₁ ⊕ₘ P₂) M (posDef_matDirectSum hP₁ hP₂) hM =
            φ.spec P₁ (involutionR P₁ Q₁) hP₁ (involutionR_posDef hP₁ hQ₁).1 +
            φ.spec P₂ (involutionR P₂ Q₂) hP₂ (involutionR_posDef hP₂ hQ₂).1 := by
        rintro _ hM rfl
        exact φ.spec_directSum P₁ (involutionR P₁ Q₁) P₂ (involutionR P₂ Q₂)
          hP₁ (involutionR_posDef hP₁ hQ₁).1 hP₂ (involutionR_posDef hP₂ hQ₂).1
      exact hgen _ _ hR
    rw [hspec_eq, Multiset.map_add]
  spec_tensor := fun P₁ Q₁ P₂ Q₂ hP₁ hQ₁ hP₂ hQ₂ => by
    have hR := involutionR_matTensor hP₁ hQ₁ hP₂ hQ₂
    have hspec_eq :
        φ.spec (P₁ ⊗ₘ P₂) (involutionR (P₁ ⊗ₘ P₂) (Q₁ ⊗ₘ Q₂))
          (posDef_matTensor hP₁ hP₂)
          (involutionR_posDef (posDef_matTensor hP₁ hP₂) (posDef_matTensor hQ₁ hQ₂)).1 =
        multisetPairMul
          (φ.spec P₁ (involutionR P₁ Q₁) hP₁ (involutionR_posDef hP₁ hQ₁).1)
          (φ.spec P₂ (involutionR P₂ Q₂) hP₂ (involutionR_posDef hP₂ hQ₂).1) := by
      have hgen : ∀ (M : Matrix (Fin _) (Fin _) ℂ) (hM : M.PosDef),
          M = involutionR P₁ Q₁ ⊗ₘ involutionR P₂ Q₂ →
          φ.spec (P₁ ⊗ₘ P₂) M (posDef_matTensor hP₁ hP₂) hM =
            multisetPairMul
              (φ.spec P₁ (involutionR P₁ Q₁) hP₁ (involutionR_posDef hP₁ hQ₁).1)
              (φ.spec P₂ (involutionR P₂ Q₂) hP₂ (involutionR_posDef hP₂ hQ₂).1) := by
        rintro _ hM rfl
        exact φ.spec_tensor P₁ (involutionR P₁ Q₁) P₂ (involutionR P₂ Q₂)
          hP₁ (involutionR_posDef hP₁ hQ₁).1 hP₂ (involutionR_posDef hP₂ hQ₂).1
      exact hgen _ _ hR
    rw [hspec_eq, multisetPairMul_map_rpow
      (φ.spec_pos P₁ _ hP₁ _) (φ.spec_pos P₂ _ hP₂ _) (1 / d)]

/-- Explicit reading formula `(𝒥_d φ)(P, Q) = ∑_{x ∈ x_φ(τ(P, Q))} x^{1/d}`. -/
lemma reciprocalOrderDual_val {d : ℝ} (hd : 0 < d) (φ : OrderSpectralTest d)
    {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef) :
    (reciprocalOrderDual hd φ).val P Q hP hQ =
      ((φ.spec P (involutionR P Q) hP (involutionR_posDef hP hQ).1).map
        (fun x => x ^ (1 / d))).sum := rfl

/-- Transport of `OrderSpectralTest` along an order equality `d₁ = d₂`. -/
def OrderSpectralTest.castOrder {d₁ d₂ : ℝ} (h : d₁ = d₂)
    (φ : OrderSpectralTest d₁) : OrderSpectralTest d₂ :=
  h ▸ φ

@[simp]
lemma OrderSpectralTest.castOrder_spec {d₁ d₂ : ℝ} (h : d₁ = d₂) (φ : OrderSpectralTest d₁)
    {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef) :
    (φ.castOrder h).spec P Q hP hQ = φ.spec P Q hP hQ := by
  subst h; rfl

/-- **Exact Reciprocal-Order Duality Involution Theorem**:
    `𝒥_{1/d}(𝒥_d φ) = φ` (both on the entire positive-root spectrum and on scalar test values!). -/
theorem reciprocalOrderDual_involutive_spec {d : ℝ} (hd : 0 < d) (φ : OrderSpectralTest d)
    {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef) :
    (reciprocalOrderDual (one_div_pos.mpr hd) (reciprocalOrderDual hd φ)).spec P Q hP hQ =
      φ.spec P Q hP hQ := by
  change ((φ.spec P (involutionR P (involutionR P Q)) hP
    (involutionR_posDef hP (involutionR_posDef hP hQ).1).1).map (fun x => x ^ (1 / d))).map
      (fun y => y ^ (1 / (1 / d))) = φ.spec P Q hP hQ
  have hRR : involutionR P (involutionR P Q) = Q := involutionR_involutive hP hQ
  have hspec_eq :
      φ.spec P (involutionR P (involutionR P Q)) hP
        (involutionR_posDef hP (involutionR_posDef hP hQ).1).1 =
      φ.spec P Q hP hQ := by
    have hgen : ∀ (M : Matrix (Fin D) (Fin D) ℂ) (hM : M.PosDef),
        M = Q → φ.spec P M hP hM = φ.spec P Q hP hQ := by
      rintro _ hM rfl; rfl
    exact hgen _ _ hRR
  rw [hspec_eq, Multiset.map_map]
  have hid : ∀ x ∈ φ.spec P Q hP hQ,
      ((fun y : ℝ => y ^ (1 / (1 / d))) ∘ (fun x : ℝ => x ^ (1 / d))) x = x := by
    intro x hx
    have hx_pos : 0 < x := φ.spec_pos P Q hP hQ x hx
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (le_of_lt hx_pos), one_div_one_div,
      one_div_mul_cancel (ne_of_gt hd), Real.rpow_one]
  rw [Multiset.map_congr rfl hid, Multiset.map_id']

theorem reciprocalOrderDual_involutive {d : ℝ} (hd : 0 < d) (φ : OrderSpectralTest d) :
    (reciprocalOrderDual (one_div_pos.mpr hd) (reciprocalOrderDual hd φ)).castOrder
      (one_div_one_div d) = φ := by
  ext D P Q hP hQ
  rw [OrderSpectralTest.castOrder_spec, reciprocalOrderDual_involutive_spec hd φ P Q hP hQ]

theorem reciprocalOrderDual_involutive_val {d : ℝ} (hd : 0 < d) (φ : OrderSpectralTest d)
    {D : ℕ} (P Q : Matrix (Fin D) (Fin D) ℂ) (hP : P.PosDef) (hQ : Q.PosDef) :
    (reciprocalOrderDual (one_div_pos.mpr hd) (reciprocalOrderDual hd φ)).val P Q hP hQ =
      φ.val P Q hP hQ := by
  unfold OrderSpectralTest.val
  rw [reciprocalOrderDual_involutive_spec hd φ P Q hP hQ]

/-- **Bijective Equivalence `Δ_d ≃ Δ_{1/d}`** for any `d > 0` (in particular all `d > 0, d ≠ 1`). -/
def reciprocalOrderDualEquiv {d : ℝ} (hd : 0 < d) :
    OrderSpectralTest d ≃ OrderSpectralTest (1 / d) where
  toFun := reciprocalOrderDual hd
  invFun := fun ψ =>
    (reciprocalOrderDual (one_div_pos.mpr hd) ψ).castOrder (one_div_one_div d)
  left_inv := reciprocalOrderDual_involutive hd
  right_inv := fun ψ => by
    apply OrderSpectralTest.ext
    funext D P Q hP hQ
    change (((reciprocalOrderDual (one_div_pos.mpr hd) ψ).castOrder (one_div_one_div d)).spec
      P (involutionR P Q) hP (involutionR_posDef hP hQ).1).map (fun x => x ^ (1 / d)) =
      ψ.spec P Q hP hQ
    rw [OrderSpectralTest.castOrder_spec]
    have hinv := reciprocalOrderDual_involutive_spec (one_div_pos.mpr hd) ψ P Q hP hQ
    change (((reciprocalOrderDual (one_div_pos.mpr hd) ψ).spec
      P (involutionR P Q) hP (involutionR_posDef hP hQ).1).map
        (fun x => x ^ (1 / (1 / (1 / d))))) = ψ.spec P Q hP hQ at hinv
    simpa only [one_div_one_div] using hinv

/-! ## 3. Petz Block Pullback Map and Single-Block Matrix Inequalities -/

/-- The Petz pullback linear map along the first-row reference pair `(P, P')`:
    `S(W) = P^{1/2} L^*((P')^{-1/2} W (P')^{-1/2}) P^{1/2}`. -/
def petzPullback {d₁ d₂ : ℕ}
    (P : Matrix (Fin d₁) (Fin d₁) ℂ) (P' : Matrix (Fin d₂) (Fin d₂) ℂ)
    (L_adj : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₁) (Fin d₁) ℂ)
    (W : Matrix (Fin d₂) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  CFC.sqrt P * L_adj ((CFC.sqrt P')⁻¹ * W * (CFC.sqrt P')⁻¹) * CFC.sqrt P

lemma sqrt_inv_sandwich_self {d : ℕ} {P' : Matrix (Fin d) (Fin d) ℂ} (hP' : P'.PosDef) :
    (CFC.sqrt P')⁻¹ * P' * (CFC.sqrt P')⁻¹ = 1 := by
  let S' := CFC.sqrt P'
  have hS'_det : IsUnit S'.det := (isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt_gen hP').isUnit
  have hsq : S' * S' = P' := CFC.sqrt_mul_sqrt_self P' hP'.posSemidef.nonneg
  calc S'⁻¹ * P' * S'⁻¹
    _ = S'⁻¹ * (S' * S') * S'⁻¹ := by rw [hsq]
    _ = (S'⁻¹ * S') * (S' * S'⁻¹) := by simp [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.nonsing_inv_mul S' hS'_det, Matrix.mul_nonsing_inv S' hS'_det, Matrix.one_mul]

lemma sqrt_inv_sandwich_involutionR {d : ℕ} {P' Q' : Matrix (Fin d) (Fin d) ℂ}
    (hP' : P'.PosDef) :
    (CFC.sqrt P')⁻¹ * involutionR P' Q' * (CFC.sqrt P')⁻¹ = Q'⁻¹ := by
  let S' := CFC.sqrt P'
  have hS'_det : IsUnit S'.det := (isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt_gen hP').isUnit
  unfold involutionR
  change S'⁻¹ * (S' * Q'⁻¹ * S') * S'⁻¹ = Q'⁻¹
  calc S'⁻¹ * (S' * Q'⁻¹ * S') * S'⁻¹
    _ = (S'⁻¹ * S') * Q'⁻¹ * (S' * S'⁻¹) := by simp [Matrix.mul_assoc]
    _ = Q'⁻¹ := by
      rw [Matrix.nonsing_inv_mul S' hS'_det, Matrix.mul_nonsing_inv S' hS'_det,
        Matrix.one_mul, Matrix.mul_one]

/-- Positivity of `petzPullback`: maps positive semidefinite operators to positive semidefinite operators. -/
lemma petzPullback_posSemidef {d₁ d₂ : ℕ}
    (P : Matrix (Fin d₁) (Fin d₁) ℂ) {P' : Matrix (Fin d₂) (Fin d₂) ℂ} (hP' : P'.PosDef)
    {L_adj : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₁) (Fin d₁) ℂ}
    (hL_pos : ∀ Y : Matrix (Fin d₂) (Fin d₂) ℂ, Y.PosSemidef → (L_adj Y).PosSemidef)
    {W : Matrix (Fin d₂) (Fin d₂) ℂ} (hW : W.PosSemidef) :
    (petzPullback P P' L_adj W).PosSemidef := by
  have hS'inv_herm : ((CFC.sqrt P')⁻¹).IsHermitian :=
    (posDef_cfc_sqrt_gen hP').inv.isHermitian
  have hS_herm : (CFC.sqrt P).IsHermitian := isHermitian_cfc_sqrt_gen P
  have hinner : ((CFC.sqrt P')⁻¹ * W * (CFC.sqrt P')⁻¹).PosSemidef := by
    have hrw : (CFC.sqrt P')⁻¹ * W * (CFC.sqrt P')⁻¹ =
        (CFC.sqrt P')⁻¹ * W * ((CFC.sqrt P')⁻¹)ᴴ := by
      rw [hS'inv_herm.eq]
    rw [hrw]
    exact hW.mul_mul_conjTranspose_same _
  have hL : (L_adj ((CFC.sqrt P')⁻¹ * W * (CFC.sqrt P')⁻¹)).PosSemidef := hL_pos _ hinner
  unfold petzPullback
  have hrw2 : CFC.sqrt P * L_adj ((CFC.sqrt P')⁻¹ * W * (CFC.sqrt P')⁻¹) * CFC.sqrt P =
      CFC.sqrt P * L_adj ((CFC.sqrt P')⁻¹ * W * (CFC.sqrt P')⁻¹) * (CFC.sqrt P)ᴴ := by
    rw [hS_herm.eq]
  rw [hrw2]
  exact hL.mul_mul_conjTranspose_same _

/-- **Step 1 of Petz Pullback Inequality (Trace Bound from `L(Q) ≤ Q'`)**:
    If `(L, L_adj)` are trace-dual, `L_adj` preserves `PosSemidef`, and `L(Q) ≤ Q'`, then
    `M := Q^{1/2} L^*((Q')⁻¹) Q^{1/2}` is positive semidefinite with `Re Tr(M) ≤ d₂`. -/
theorem petz_intertwiner_posSemidef_and_trace_le {d₁ d₂ : ℕ}
    {L : Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ}
    {L_adj : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₁) (Fin d₁) ℂ}
    (hdual : ∀ (X : Matrix (Fin d₁) (Fin d₁) ℂ) (Y : Matrix (Fin d₂) (Fin d₂) ℂ),
      Matrix.trace (L X * Y) = Matrix.trace (X * L_adj Y))
    (hL_pos : ∀ Y : Matrix (Fin d₂) (Fin d₂) ℂ, Y.PosSemidef → (L_adj Y).PosSemidef)
    {Q : Matrix (Fin d₁) (Fin d₁) ℂ} {Q' : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hQ : Q.PosDef) (hQ' : Q'.PosDef)
    (hLQ : L Q ≤ Q') :
    (CFC.sqrt Q * L_adj Q'⁻¹ * CFC.sqrt Q).PosSemidef ∧
    (Matrix.trace (CFC.sqrt Q * L_adj Q'⁻¹ * CFC.sqrt Q)).re ≤ (d₂ : ℝ) := by
  have hQ'inv_psd : (Q'⁻¹).PosSemidef := hQ'.inv.posSemidef
  have hL_psd : (L_adj Q'⁻¹).PosSemidef := hL_pos _ hQ'inv_psd
  have hSQ_herm : (CFC.sqrt Q).IsHermitian := isHermitian_cfc_sqrt_gen Q
  have hM_psd : (CFC.sqrt Q * L_adj Q'⁻¹ * CFC.sqrt Q).PosSemidef := by
    have hrw : CFC.sqrt Q * L_adj Q'⁻¹ * CFC.sqrt Q =
        CFC.sqrt Q * L_adj Q'⁻¹ * (CFC.sqrt Q)ᴴ := by rw [hSQ_herm.eq]
    rw [hrw]
    exact hL_psd.mul_mul_conjTranspose_same _
  refine ⟨hM_psd, ?_⟩
  -- Compute trace(M) = trace(L(Q) * Q'⁻¹)
  have htrM : Matrix.trace (CFC.sqrt Q * L_adj Q'⁻¹ * CFC.sqrt Q) =
      Matrix.trace (L Q * Q'⁻¹) := by
    calc Matrix.trace (CFC.sqrt Q * L_adj Q'⁻¹ * CFC.sqrt Q)
      _ = Matrix.trace (CFC.sqrt Q * (CFC.sqrt Q * L_adj Q'⁻¹)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((CFC.sqrt Q * CFC.sqrt Q) * L_adj Q'⁻¹) := by
        rw [Matrix.mul_assoc]
      _ = Matrix.trace (Q * L_adj Q'⁻¹) := by
        rw [CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg]
      _ = Matrix.trace (L Q * Q'⁻¹) := (hdual Q Q'⁻¹).symm
  -- Use Q' - L Q ≥ 0 conjugated by CFC.sqrt (Q'⁻¹)
  have hdiff_psd : (Q' - L Q).PosSemidef := Matrix.le_iff.mp hLQ
  let Sq' := CFC.sqrt (Q'⁻¹)
  have hSq'_herm : Sq'.IsHermitian := isHermitian_cfc_sqrt_gen (Q'⁻¹)
  have hSq'2 : Sq' * Sq' = Q'⁻¹ := CFC.sqrt_mul_sqrt_self (Q'⁻¹) hQ'inv_psd.nonneg
  have hconj_psd : (Sq' * (Q' - L Q) * Sq').PosSemidef := by
    have hrw : Sq' * (Q' - L Q) * Sq' = Sq' * (Q' - L Q) * Sq'ᴴ := by rw [hSq'_herm.eq]
    rw [hrw]
    exact hdiff_psd.mul_mul_conjTranspose_same _
  have htr_nonneg : 0 ≤ (Matrix.trace (Sq' * (Q' - L Q) * Sq')).re :=
    (isPSD_iff_posSemidef.mpr hconj_psd).trace_re_nonneg
  have hQ'_det : IsUnit Q'.det := (isUnit_iff_isUnit_det _).mp hQ'.isUnit
  have htr_diff : Matrix.trace (Sq' * (Q' - L Q) * Sq') =
      (d₂ : ℂ) - Matrix.trace (L Q * Q'⁻¹) := by
    calc Matrix.trace (Sq' * (Q' - L Q) * Sq')
      _ = Matrix.trace (Sq' * (Sq' * (Q' - L Q))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Sq' * Sq') * (Q' - L Q)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (Q'⁻¹ * (Q' - L Q)) := by rw [hSq'2]
      _ = Matrix.trace (Q'⁻¹ * Q') - Matrix.trace (Q'⁻¹ * L Q) := by
        rw [Matrix.mul_sub, trace_sub]
      _ = (d₂ : ℂ) - Matrix.trace (L Q * Q'⁻¹) := by
        rw [Matrix.nonsing_inv_mul Q' hQ'_det, Matrix.trace_one, Fintype.card_fin,
          Matrix.trace_mul_comm (Q'⁻¹) (L Q)]
  rw [htrM]
  rw [htr_diff, Complex.sub_re, Complex.natCast_re] at htr_nonneg
  linarith

/-- **Step 2 of Petz Pullback Inequality (Multiplicity-to-Operator Bound on Symmetric Isotypic Blocks)**:
    If `M` is positive semidefinite with `Re Tr(M) ≤ b_μ` (`b_μ ≥ 0`), `a_λ > 0`, and every strictly
    positive eigenvalue of `M` has multiplicity at least `a_λ`, then `M ≤ (b_μ / a_λ) • I`! -/
theorem posSemidef_le_smul_one_of_trace_and_multiplicity {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef)
    {a_lam b_mu : ℝ} (ha : 0 < a_lam) (hb : 0 ≤ b_mu)
    (htr : (Matrix.trace M).re ≤ b_mu)
    (hmult : ∀ i : Fin d, 0 < hM.isHermitian.eigenvalues i →
      a_lam ≤ ((Finset.univ.filter
        (fun j : Fin d => hM.isHermitian.eigenvalues j = hM.isHermitian.eigenvalues i)).card : ℝ)) :
    M ≤ ((b_mu / a_lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let ev := hM.isHermitian.eigenvalues
  have hev_nonneg : ∀ j : Fin d, 0 ≤ ev j := fun j => hM.eigenvalues_nonneg j
  have hsum_ev : ∑ j : Fin d, ev j = (Matrix.trace M).re := by
    have htr_c := hM.isHermitian.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re htr_c
    simpa [ev] using hre.symm
  have hev_le : ∀ i : Fin d, ev i ≤ b_mu / a_lam := by
    intro i
    by_cases hi : 0 < ev i
    · let S := Finset.univ.filter (fun j : Fin d => ev j = ev i)
      have hcard : a_lam ≤ (S.card : ℝ) := hmult i hi
      have hsum_S : (S.card : ℝ) * ev i = ∑ j ∈ S, ev j := by
        have hconst : ∑ j ∈ S, ev j = ∑ _j ∈ S, ev i :=
          Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hS_le_all : ∑ j ∈ S, ev j ≤ ∑ j : Fin d, ev j :=
        Finset.sum_le_univ_sum_of_nonneg hev_nonneg
      have hmul_le : a_lam * ev i ≤ b_mu := by
        calc a_lam * ev i
          _ ≤ (S.card : ℝ) * ev i := mul_le_mul_of_nonneg_right hcard (le_of_lt hi)
          _ = ∑ j ∈ S, ev j := hsum_S
          _ ≤ ∑ j : Fin d, ev j := hS_le_all
          _ ≤ b_mu := hsum_ev.le.trans htr
      exact (le_div_iff₀ ha).mpr (by linarith)
    · have hi0 : ev i = 0 := le_antisymm (not_lt.mp hi) (hev_nonneg i)
      rw [hi0]
      exact div_nonneg hb (le_of_lt ha)
  -- Use spectral decomposition M = U * diag(ev) * star U
  rw [Matrix.le_iff]
  let U := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin d) ℂ := hM.isHermitian.eigenvectorUnitary.2
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨star U, hU_mul_star⟩
  have hM_spec : M = U * Matrix.diagonal (fun i => (ev i : ℂ)) * star U := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hM.isHermitian.spectral_theorem
  have hdiag_const : Matrix.diagonal (fun _ : Fin d => ((b_mu / a_lam : ℝ) : ℂ)) =
      ((b_mu / a_lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have h1_spec : (((b_mu / a_lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      U * Matrix.diagonal (fun _ : Fin d => ((b_mu / a_lam : ℝ) : ℂ)) * star U := by
    rw [hdiag_const, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul_star]
  have hdiff : (((b_mu / a_lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - M =
      U * Matrix.diagonal (fun i => (((b_mu / a_lam - ev i : ℝ) : ℂ))) * star U := by
    rw [h1_spec, hM_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  refine hU_unit.posSemidef_star_right_conjugate_iff.mpr ?_
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  rw [Complex.nonneg_iff]
  exact ⟨sub_nonneg.mpr (hev_le i), by simp⟩

/-- **Step 3 — Petz Block Pullback Core Matrix Inequality Theorem (Single Block)**:
    For positive definite `(P, Q)` and `(P', Q')`, and a positive linear adjoint map `L_adj`:
    1. If `L_adj 1 = 1` (unital), then `S(P') = P`;
    2. If `L_adj 1 ≤ 1` (sub-unital), then `S(P') ≤ P`;
    3. If `Q^{1/2} L_adj((Q')⁻¹) Q^{1/2} ≤ (b_μ / a_λ) I`, then conjugation by `Q^{-1/2} P^{1/2}`
       yields the exact second-row inversion sandwich upper bound
       `S(R(P', Q')) ≤ (b_μ / a_λ) R(P, Q)`! -/
theorem petzPullback_single_block_core {d₁ d₂ : ℕ}
    {P Q : Matrix (Fin d₁) (Fin d₁) ℂ} {P' Q' : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hP' : P'.PosDef)
    (L_adj : Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₁) (Fin d₁) ℂ)
    {c : ℝ}
    (hintertwine : CFC.sqrt Q * L_adj Q'⁻¹ * CFC.sqrt Q ≤
      (c : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) :
    ((L_adj 1 = 1 → petzPullback P P' L_adj P' = P) ∧
     (L_adj 1 ≤ 1 → petzPullback P P' L_adj P' ≤ P)) ∧
    petzPullback P P' L_adj (involutionR P' Q') ≤ (c : ℂ) • involutionR P Q := by
  have hSP_sq : CFC.sqrt P * CFC.sqrt P = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hSP_herm : (CFC.sqrt P).IsHermitian := isHermitian_cfc_sqrt_gen P
  have hfirst_unital : L_adj 1 = 1 → petzPullback P P' L_adj P' = P := by
    intro hunital
    unfold petzPullback
    rw [sqrt_inv_sandwich_self hP', hunital, Matrix.mul_one, hSP_sq]
  have hfirst_subunital : L_adj 1 ≤ 1 → petzPullback P P' L_adj P' ≤ P := by
    intro hsub
    unfold petzPullback
    rw [sqrt_inv_sandwich_self hP', Matrix.le_iff]
    have hdiff : P - CFC.sqrt P * L_adj 1 * CFC.sqrt P =
        CFC.sqrt P * (1 - L_adj 1) * (CFC.sqrt P)ᴴ := by
      nth_rw 1 [← hSP_sq, hSP_herm.eq]
      simp [Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact (Matrix.le_iff.mp hsub).mul_mul_conjTranspose_same _
  refine ⟨⟨hfirst_unital, hfirst_subunital⟩, ?_⟩
  -- Second-row sandwich bound via congruence by C = P^{1/2} Q^{-1/2}
  unfold petzPullback
  rw [sqrt_inv_sandwich_involutionR hP']
  let SP := CFC.sqrt P
  have hSP_herm' : SP.IsHermitian := hSP_herm
  let SQ := CFC.sqrt Q
  let SQinv := SQ⁻¹
  have hSQ_pd : SQ.PosDef := posDef_cfc_sqrt_gen hQ
  have hSQ_det : IsUnit SQ.det := (isUnit_iff_isUnit_det _).mp hSQ_pd.isUnit
  have hSQinv_herm : SQinv.IsHermitian := hSQ_pd.inv.isHermitian
  have hSQinv2 : SQinv * SQinv = Q⁻¹ := cfc_sqrt_inv_mul_inv_gen hQ
  let C : Matrix (Fin d₁) (Fin d₁) ℂ := SP * SQinv
  have hCH : Cᴴ = SQinv * SP := by
    simp [C, conjTranspose_mul, hSP_herm'.eq, hSQinv_herm.eq]
  have hC_lhs : C * (SQ * L_adj Q'⁻¹ * SQ) * Cᴴ = SP * L_adj Q'⁻¹ * SP := by
    rw [hCH]
    dsimp only [C]
    calc (SP * SQinv) * (SQ * L_adj Q'⁻¹ * SQ) * (SQinv * SP)
      _ = SP * (SQinv * SQ) * L_adj Q'⁻¹ * (SQ * SQinv) * SP := by simp [Matrix.mul_assoc]
      _ = SP * L_adj Q'⁻¹ * SP := by
        rw [Matrix.nonsing_inv_mul SQ hSQ_det, Matrix.mul_nonsing_inv SQ hSQ_det,
          Matrix.mul_one, Matrix.mul_one]
  have hC_rhs : C * ((c : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) * Cᴴ =
      (c : ℂ) • involutionR P Q := by
    rw [hCH, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    congr 1
    dsimp only [C]
    calc (SP * SQinv) * (SQinv * SP)
      _ = SP * (SQinv * SQinv) * SP := by simp [Matrix.mul_assoc]
      _ = involutionR P Q := by rw [hSQinv2]; rfl
  rw [Matrix.le_iff]
  have hdiff_conj :
      (c : ℂ) • involutionR P Q - SP * L_adj Q'⁻¹ * SP =
        C * (((c : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) -
          (SQ * L_adj Q'⁻¹ * SQ)) * Cᴴ := by
    rw [← hC_rhs, ← hC_lhs, Matrix.mul_sub, Matrix.sub_mul]
  change ((c : ℂ) • involutionR P Q - SP * L_adj Q'⁻¹ * SP).PosSemidef
  rw [hdiff_conj]
  exact (Matrix.le_iff.mp hintertwine).mul_mul_conjTranspose_same C

/-- **Full Petz Instrument Block Pullback Theorem (§3 Complete Statement)**:
    Combines multi-outcome instrument first-row sum recovery `∑_μ S_μ(P'_μ) = P`,
    input-block trace preservation `∑_λ Tr(S_{λ,μ}(W)) = Tr(W)`, and the multiplicity-driven
    second-row inversion sandwich upper bound `S_μ(R(P'_μ, Q'_μ)) ≤ (b_μ / a_λ) R(P, Q)`. -/
theorem petzPullback_instrument_full_theorem {d₁ d₂ M_out : ℕ}
    {P Q : Matrix (Fin d₁) (Fin d₁) ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    (P' Q' : Fin M_out → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hP' : ∀ μ, (P' μ).PosDef) (hQ' : ∀ μ, (Q' μ).PosDef)
    (L : Fin M_out → (Matrix (Fin d₁) (Fin d₁) ℂ →ₗ[ℂ] Matrix (Fin d₂) (Fin d₂) ℂ))
    (L_adj : Fin M_out → (Matrix (Fin d₂) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₁) (Fin d₁) ℂ))
    (hdual : ∀ μ X Y, Matrix.trace (L μ X * Y) = Matrix.trace (X * L_adj μ Y))
    (hL_pos : ∀ μ Y, Y.PosSemidef → (L_adj μ Y).PosSemidef)
    (hunital_sum : ∑ μ : Fin M_out, L_adj μ 1 = 1)
    (hLQ : ∀ μ, L μ Q ≤ Q' μ)
    {a_lam : ℝ} (ha : 0 < a_lam)
    (b_mu : Fin M_out → ℝ) (hb : ∀ μ, (d₂ : ℝ) ≤ b_mu μ)
    (hmult : ∀ μ (i : Fin d₁),
      0 < (petz_intertwiner_posSemidef_and_trace_le (hdual μ) (hL_pos μ) hQ (hQ' μ) (hLQ μ)).1.isHermitian.eigenvalues i →
      a_lam ≤ ((Finset.univ.filter (fun j : Fin d₁ =>
        (petz_intertwiner_posSemidef_and_trace_le (hdual μ) (hL_pos μ) hQ (hQ' μ) (hLQ μ)).1.isHermitian.eigenvalues j =
        (petz_intertwiner_posSemidef_and_trace_le (hdual μ) (hL_pos μ) hQ (hQ' μ) (hLQ μ)).1.isHermitian.eigenvalues i)).card : ℝ)) :
    (∑ μ : Fin M_out, petzPullback P (P' μ) (L_adj μ) (P' μ) = P) ∧
    (∀ μ : Fin M_out,
      petzPullback P (P' μ) (L_adj μ) (involutionR (P' μ) (Q' μ)) ≤
        ((b_mu μ / a_lam : ℝ) : ℂ) • involutionR P Q) := by
  refine ⟨?_, fun μ => ?_⟩
  · have hterm : ∀ μ : Fin M_out,
        petzPullback P (P' μ) (L_adj μ) (P' μ) =
          CFC.sqrt P * L_adj μ 1 * CFC.sqrt P := by
      intro μ
      unfold petzPullback
      rw [sqrt_inv_sandwich_self (hP' μ)]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hunital_sum, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  · obtain ⟨hM_psd, hM_tr⟩ :=
      petz_intertwiner_posSemidef_and_trace_le (hdual μ) (hL_pos μ) hQ (hQ' μ) (hLQ μ)
    have htr_b : (Matrix.trace (CFC.sqrt Q * L_adj μ (Q' μ)⁻¹ * CFC.sqrt Q)).re ≤ b_mu μ :=
      le_trans hM_tr (hb μ)
    have hb0 : 0 ≤ b_mu μ := le_trans (Nat.cast_nonneg d₂) (hb μ)
    have hop : CFC.sqrt Q * L_adj μ (Q' μ)⁻¹ * CFC.sqrt Q ≤
        ((b_mu μ / a_lam : ℝ) : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ) :=
      posSemidef_le_smul_one_of_trace_and_multiplicity hM_psd ha hb0 htr_b (hmult μ)
    exact (petzPullback_single_block_core hP hQ (hP' μ) (L_adj μ) hop).2

/-- Input-block instrument trace-preservation lemma: if `∑_λ L_λ(P_λ) = P'`, then for fixed
    output block `P'`, the Petz pullback instrument `W ↦ (S_λ(W))_λ` is trace-preserving:
    `∑_λ Tr(S_λ(W)) = Tr(W)`. -/
theorem petzPullback_sum_trace_preserving {L_in : ℕ}
    (d_in : Fin L_in → ℕ) {d_out : ℕ}
    (P : ∀ lam : Fin L_in, Matrix (Fin (d_in lam)) (Fin (d_in lam)) ℂ)
    (hP : ∀ lam, (P lam).PosDef)
    {P' : Matrix (Fin d_out) (Fin d_out) ℂ} (hP' : P'.PosDef)
    (L : ∀ lam : Fin L_in,
      Matrix (Fin (d_in lam)) (Fin (d_in lam)) ℂ →ₗ[ℂ] Matrix (Fin d_out) (Fin d_out) ℂ)
    (L_adj : ∀ lam : Fin L_in,
      Matrix (Fin d_out) (Fin d_out) ℂ →ₗ[ℂ] Matrix (Fin (d_in lam)) (Fin (d_in lam)) ℂ)
    (hdual : ∀ lam X Y, Matrix.trace (L lam X * Y) = Matrix.trace (X * L_adj lam Y))
    (hsumP : ∑ lam : Fin L_in, L lam (P lam) = P')
    (W : Matrix (Fin d_out) (Fin d_out) ℂ) :
    ∑ lam : Fin L_in, Matrix.trace (petzPullback (P lam) P' (L_adj lam) W) = Matrix.trace W := by
  let S' := CFC.sqrt P'
  have hS'_det : IsUnit S'.det := (isUnit_iff_isUnit_det _).mp (posDef_cfc_sqrt_gen hP').isUnit
  have hS'2 : S' * S' = P' := CFC.sqrt_mul_sqrt_self P' hP'.posSemidef.nonneg
  have hterm : ∀ lam : Fin L_in,
      Matrix.trace (petzPullback (P lam) P' (L_adj lam) W) =
        Matrix.trace (L lam (P lam) * (S'⁻¹ * W * S'⁻¹)) := by
    intro lam
    unfold petzPullback
    calc Matrix.trace (CFC.sqrt (P lam) * L_adj lam (S'⁻¹ * W * S'⁻¹) * CFC.sqrt (P lam))
      _ = Matrix.trace (CFC.sqrt (P lam) * (CFC.sqrt (P lam) * L_adj lam (S'⁻¹ * W * S'⁻¹))) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((CFC.sqrt (P lam) * CFC.sqrt (P lam)) * L_adj lam (S'⁻¹ * W * S'⁻¹)) := by
        rw [← Matrix.mul_assoc]
      _ = Matrix.trace (P lam * L_adj lam (S'⁻¹ * W * S'⁻¹)) := by
        rw [CFC.sqrt_mul_sqrt_self (P lam) (hP lam).posSemidef.nonneg]
      _ = Matrix.trace (L lam (P lam) * (S'⁻¹ * W * S'⁻¹)) := (hdual lam _ _).symm
  simp_rw [hterm, ← trace_sum, ← Finset.sum_mul, hsumP]
  calc Matrix.trace (P' * (S'⁻¹ * W * S'⁻¹))
    _ = Matrix.trace ((S' * S') * (S'⁻¹ * W * S'⁻¹)) := by rw [hS'2]
    _ = Matrix.trace (S' * (S' * S'⁻¹) * W * S'⁻¹) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (S' * W * S'⁻¹) := by
      rw [Matrix.mul_nonsing_inv S' hS'_det, Matrix.mul_one]
    _ = Matrix.trace (S'⁻¹ * (S' * W)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace W := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S' hS'_det, Matrix.one_mul]

end QuantumReversibility
