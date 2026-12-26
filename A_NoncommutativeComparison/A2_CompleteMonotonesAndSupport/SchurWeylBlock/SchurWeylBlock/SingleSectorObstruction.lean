module

public import SchurWeylBlock.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-!
# Pillar I: Single-Sector Partial-Trace Distortion and Fixed-Source CP Impossibility

This module formalizes the representation-theoretic and operator-algebraic obstructions against
extracting a multi-sector tensor product from a single irreducible Schur-Weyl sector:

1. **`GL₂(ℂ)` Symmetric-Square and Antisymmetric-Singlet Isometric Embeddings**:
   - Explicit orthonormal intertwiners `V_Sym2 : ℂ³ → ℂ² ⊗ ℂ²` (`|00⟩, (|01⟩+|10⟩)/√2, |11⟩`)
     and `V_Alt2 : ℂ¹ → ℂ² ⊗ ℂ²` (`ψ₋ = (|01⟩-|10⟩)/√2`), together with `Fin 4` reindexed forms;
   - Orthogonality and completeness `V_Sym2ᴴ V_Sym2 = I₃`, `V_Alt2ᴴ V_Alt2 = I₁`,
     `V_Sym2ᴴ V_Alt2 = 0`, `V_Sym2 V_Sym2ᴴ + V_Alt2 V_Alt2ᴴ = I₄`;
   - Genuine matrix representations `piSym2 X = V_Sym2ᴴ (X ⊗ X) V_Sym2 ∈ M₃(ℂ)` and
     `piAlt2 X = V_Alt2ᴴ (X ⊗ X) V_Alt2 = det(X) I₁`, intertwining identities, multiplicativity
     `piSym2 (X Y) = piSym2 X * piSym2 Y`, and preservation of `IsHermitian`, `IsPSD`, and
     strict positive definiteness `IsPosDef`.
2. **Single-Intertwiner Partial-Trace Distortion and Two-Branch Full-Source Recovery**:
   - For `P = diag(a, b)` (`a > 0, b > 0`), `Tr₂(V_Sym2 piSym2(P) V_Sym2ᴴ) = diag(a² + ab/2, ab/2 + b²)`,
     which is proportional to `P` **if and only if** `a = b` (at `a = 2, b = 1`, `diag(5, 2)` is
     not proportional to `diag(2, 1)`);
   - Restoring the antisymmetric branch `Tr₂(V_Alt2 piAlt2(P) V_Alt2ᴴ) = diag(ab/2, ab/2)` yields
     the exact universal recovery `Tr₂(V_Sym2 piSym2(X) V_Sym2ᴴ + V_Alt2 piAlt2(X) V_Alt2ᴴ) = Tr₂(X ⊗ X) = (Tr X) X`
     for **every** `X ∈ M₂(ℂ)`.
3. **Fixed-Source `Sym²(ℂ²)` Linear and Completely Positive Impossibility Theorem**:
   - Explicit construction of seven strictly positive-definite `2 × 2` Hermitian matrices
     `X₀, X₁, X₂, X₃, D₁, D₂, D₃`, rigorous proof of `IsPosDef` for all seven, exact `M₃(ℂ)`
     duality identity `(1/4) ∑_{k=0}^3 piSym2(X_k) = (13/8) piSym2(D₁) - (1/4) piSym2(D₂) - (1/4) piSym2(D₃) = diag(4, 5, 4)`,
     and singlet determinant mismatch `3 ≠ 5`;
   - Unconditional no-go theorems excluding any `ℂ`-linear map (and hence any `KrausCPMap`)
     extracting `s (X ⊗ X)` or `s det(X)` from `piSym2(X)` across the positive-definite cone
     for any nonzero `s ∈ ℂ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SchurWeylBlock.SingleSectorObstruction

open Matrix BigOperators SchurWeylBlock
open scoped ComplexConjugate

/-! ## 1. Algebraic Normalization of `1 / √2` in `ℂ` -/

/-- Complex embedding of `√2`. -/
def sqrt2C : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- Normalized amplitude `1 / √2 = √2 / 2` in `ℂ`. -/
def invSqrt2 : ℂ := sqrt2C / 2

lemma sqrt2C_sq : sqrt2C ^ 2 = 2 := by
  dsimp [sqrt2C]
  norm_cast
  exact Real.sq_sqrt (by norm_num)

lemma sqrt2C_mul_self : sqrt2C * sqrt2C = 2 := by
  have h := sqrt2C_sq
  linear_combination h

@[simp]
lemma star_sqrt2C : star sqrt2C = sqrt2C := by
  simp [sqrt2C]

@[simp]
lemma conj_sqrt2C : starRingEnd ℂ sqrt2C = sqrt2C := by
  simp [sqrt2C]

@[simp]
lemma star_invSqrt2 : star invSqrt2 = invSqrt2 := by
  simp [invSqrt2]

@[simp]
lemma conj_invSqrt2 : starRingEnd ℂ invSqrt2 = invSqrt2 := by
  dsimp [invSqrt2]
  rw [map_div₀, conj_sqrt2C, map_ofNat]

lemma invSqrt2_eq_one_div_sqrt2 : invSqrt2 = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
  dsimp [invSqrt2, sqrt2C]
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  field_simp [hne]
  exact sqrt2C_sq

lemma invSqrt2_mul_self : invSqrt2 * invSqrt2 = (1 : ℂ) / 2 := by
  dsimp [invSqrt2]
  calc (sqrt2C / 2) * (sqrt2C / 2) = (sqrt2C ^ 2) / 4 := by ring
    _ = 2 / 4 := by rw [sqrt2C_sq]
    _ = (1 : ℂ) / 2 := by norm_num

lemma invSqrt2_sq : invSqrt2 ^ 2 = (1 : ℂ) / 2 := by
  have h := invSqrt2_mul_self
  linear_combination h

lemma invSqrt2_cube : invSqrt2 ^ 3 = invSqrt2 / 2 := by
  calc invSqrt2 ^ 3 = invSqrt2 ^ 2 * invSqrt2 := by ring
    _ = ((1 : ℂ) / 2) * invSqrt2 := by rw [invSqrt2_sq]
    _ = invSqrt2 / 2 := by ring

lemma invSqrt2_fourth : invSqrt2 ^ 4 = (1 : ℂ) / 4 := by
  calc invSqrt2 ^ 4 = (invSqrt2 ^ 2) ^ 2 := by ring
    _ = ((1 : ℂ) / 2) ^ 2 := by rw [invSqrt2_sq]
    _ = (1 : ℂ) / 4 := by norm_num

/-! ## 2. `GL₂(ℂ)` Symmetric-Square and Antisymmetric-Singlet Isometric Intertwiners -/

/-- Canonical isometric embedding `V_Sym2 : ℂ³ → ℂ² ⊗ ℂ²` onto the symmetric subspace
spanned by `|00⟩`, `(|01⟩ + |10⟩)/√2`, and `|11⟩`. -/
def V_Sym2 : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun p k =>
    if p.1 = 0 ∧ p.2 = 0 ∧ k = 0 then 1
    else if p.1 = 0 ∧ p.2 = 1 ∧ k = 1 then invSqrt2
    else if p.1 = 1 ∧ p.2 = 0 ∧ k = 1 then invSqrt2
    else if p.1 = 1 ∧ p.2 = 1 ∧ k = 2 then 1
    else 0

/-- Canonical isometric embedding `V_Alt2 : ℂ¹ → ℂ² ⊗ ℂ²` onto the antisymmetric singlet line
spanned by `ψ₋ = (|01⟩ - |10⟩)/√2`. -/
def V_Alt2 : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ :=
  fun p _ =>
    if p.1 = 0 ∧ p.2 = 1 then invSqrt2
    else if p.1 = 1 ∧ p.2 = 0 then -invSqrt2
    else 0

/-- Canonical bijection `Fin 2 × Fin 2 ≃ Fin 4` (`(i, j) ↦ 2 * i + j`). -/
def twoQubitEquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- `Fin 4`-indexed symmetric-square isometric embedding `M_{4 × 3}(ℂ)`. -/
def V_Sym2_fin4 : Matrix (Fin 4) (Fin 3) ℂ :=
  Matrix.reindex twoQubitEquivFin4 (Equiv.refl (Fin 3)) V_Sym2

/-- `Fin 4`-indexed antisymmetric-singlet isometric embedding `M_{4 × 1}(ℂ)`. -/
def V_Alt2_fin4 : Matrix (Fin 4) (Fin 1) ℂ :=
  Matrix.reindex twoQubitEquivFin4 (Equiv.refl (Fin 1)) V_Alt2

/-- `Fin 4`-indexed Kronecker square `X ⊗ X ∈ M₄(ℂ)`. -/
def tensorSqFin4 (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex twoQubitEquivFin4 twoQubitEquivFin4 (X ⊗ₘ X)

theorem V_Sym2_isometry : V_Sym2ᴴ * V_Sym2 = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  all_goals simp [V_Sym2, invSqrt2_mul_self]
  norm_num

theorem V_Alt2_isometry : V_Alt2ᴴ * V_Alt2 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [V_Alt2, invSqrt2_mul_self]
  norm_num

theorem V_Sym2_orth_Alt2 : V_Sym2ᴴ * V_Alt2 = (0 : Matrix (Fin 3) (Fin 1) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [V_Sym2, V_Alt2]

theorem V_Alt2_orth_Sym2 : V_Alt2ᴴ * V_Sym2 = (0 : Matrix (Fin 1) (Fin 3) ℂ) := by
  have h := congr_arg conjTranspose V_Sym2_orth_Alt2
  simpa [conjTranspose_mul, conjTranspose_conjTranspose] using h

theorem V_Sym2_Alt2_complete :
    V_Sym2 * V_Sym2ᴴ + V_Alt2 * V_Alt2ᴴ =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three,
    Fin.sum_univ_one]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
  all_goals simp [V_Sym2, V_Alt2, Prod.ext_iff, invSqrt2_mul_self]
  all_goals norm_num

theorem V_Sym2_Alt2_complete_fin4 :
    V_Sym2_fin4 * V_Sym2_fin4ᴴ + V_Alt2_fin4 * V_Alt2_fin4ᴴ =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := twoQubitEquivFin4.surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := twoQubitEquivFin4.surjective j
  have h := congr_fun (congr_fun V_Sym2_Alt2_complete (i₁, i₂)) (j₁, j₂)
  simpa [V_Sym2_fin4, V_Alt2_fin4, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
    twoQubitEquivFin4.injective.eq_iff] using h

/-- Genuine `3 × 3` symmetric-square representation `π_{Sym²}(X) = V_Sym2ᴴ (X ⊗ X) V_Sym2`. -/
def piSym2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  V_Sym2ᴴ * (X ⊗ₘ X) * V_Sym2

/-- Genuine `1 × 1` antisymmetric-singlet representation `π_{Λ²}(X) = V_Alt2ᴴ (X ⊗ X) V_Alt2`. -/
def piAlt2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  V_Alt2ᴴ * (X ⊗ₘ X) * V_Alt2

theorem piAlt2_eq_det (X : Matrix (Fin 2) (Fin 2) ℂ) :
    piAlt2 X = X.det • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i; fin_cases j
  simp only [piAlt2, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, tensorProd_apply, Matrix.det_fin_two, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  simp [V_Alt2]
  ring_nf
  rw [invSqrt2_sq]
  ring

theorem piAlt2_entry_eq_det (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (V_Alt2ᴴ * (X ⊗ₘ X) * V_Alt2) 0 0 = X.det := by
  change piAlt2 X 0 0 = X.det
  rw [piAlt2_eq_det]
  simp

theorem piSym2_intertwine (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (X ⊗ₘ X) * V_Sym2 = V_Sym2 * piSym2 X := by
  ext ⟨i₁, i₂⟩ k
  simp only [piSym2, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, tensorProd_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k
  all_goals simp [V_Sym2]
  all_goals ring_nf
  all_goals simp only [invSqrt2_sq, invSqrt2_cube]
  all_goals ring

theorem piAlt2_intertwine (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (X ⊗ₘ X) * V_Alt2 = V_Alt2 * piAlt2 X := by
  ext ⟨i₁, i₂⟩ k
  rw [piAlt2_eq_det]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    tensorProd_apply, Matrix.det_fin_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k <;>
    (simp [V_Alt2]; ring)

theorem piSym2_one : piSym2 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  dsimp [piSym2]
  rw [tensorProd_one, Matrix.mul_one, V_Sym2_isometry]

theorem piSym2_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    piSym2 (X * Y) = piSym2 X * piSym2 Y := by
  calc piSym2 (X * Y)
      = V_Sym2ᴴ * ((X ⊗ₘ X) * ((Y ⊗ₘ Y) * V_Sym2)) := by
          dsimp [piSym2]
          rw [← tensorProd_mul]
          simp only [Matrix.mul_assoc]
    _ = V_Sym2ᴴ * ((X ⊗ₘ X) * (V_Sym2 * piSym2 Y)) := by rw [piSym2_intertwine]
    _ = (V_Sym2ᴴ * (X ⊗ₘ X) * V_Sym2) * piSym2 Y := by simp only [Matrix.mul_assoc]
    _ = piSym2 X * piSym2 Y := rfl

theorem piSym2_conjTranspose (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (piSym2 X)ᴴ = piSym2 (Xᴴ) := by
  dsimp [piSym2]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, tensorProd_conjTranspose,
    Matrix.mul_assoc]

theorem piSym2_isHermitian {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    (piSym2 X).IsHermitian := by
  dsimp [Matrix.IsHermitian]
  rw [piSym2_conjTranspose, hX.eq]

theorem piSym2_isPSD {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsPSD X) :
    IsPSD (piSym2 X) :=
  (hX.tensorProd hX).conjTranspose_mul_mul V_Sym2

theorem piSym2_isPosDef {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsPosDef X) :
    IsPosDef (piSym2 X) :=
  (hX.tensorProd hX).conjTranspose_mul_mul_of_isometry V_Sym2_isometry

/-! ## 3. Single-Intertwiner Partial-Trace Distortion vs. Full-Source Exact Recovery -/

/-- Real diagonal `2 × 2` matrix `diag(a, b)` embedded into `M₂(ℂ)`. -/
def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((a : ℝ) : ℂ), ((b : ℝ) : ℂ)]

lemma diag2_isPosDef {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPosDef (diag2 a b) := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2]
  · have hmul : (diag2 a b).mulVec v = fun i => if i = 0 then (a : ℂ) * v 0 else (b : ℂ) * v 1 := by
      ext i
      fin_cases i <;> simp [diag2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hq : (star v ⬝ᵥ (diag2 a b).mulVec v).re =
        a * Complex.normSq (v 0) + b * Complex.normSq (v 1) := by
      rw [hmul]
      have hdot : star v ⬝ᵥ (fun i : Fin 2 => if i = 0 then (a : ℂ) * v 0 else (b : ℂ) * v 1) =
          starRingEnd ℂ (v 0) * ((a : ℂ) * v 0) + starRingEnd ℂ (v 1) * ((b : ℂ) * v 1) := by
        simp [dotProduct, Fin.sum_univ_two]
      rw [hdot, Complex.add_re]
      have h0 : (starRingEnd ℂ (v 0) * ((a : ℂ) * v 0)).re = a * Complex.normSq (v 0) := by
        calc (starRingEnd ℂ (v 0) * ((a : ℂ) * v 0)).re
            = ((a : ℂ) * (starRingEnd ℂ (v 0) * v 0)).re := by ring_nf
          _ = ((a : ℂ) * (Complex.normSq (v 0) : ℂ)).re := by
              rw [← Complex.normSq_eq_conj_mul_self]
          _ = a * Complex.normSq (v 0) := by norm_cast
      have h1 : (starRingEnd ℂ (v 1) * ((b : ℂ) * v 1)).re = b * Complex.normSq (v 1) := by
        calc (starRingEnd ℂ (v 1) * ((b : ℂ) * v 1)).re
            = ((b : ℂ) * (starRingEnd ℂ (v 1) * v 1)).re := by ring_nf
          _ = ((b : ℂ) * (Complex.normSq (v 1) : ℂ)).re := by
              rw [← Complex.normSq_eq_conj_mul_self]
          _ = b * Complex.normSq (v 1) := by norm_cast
      rw [h0, h1]
    rw [hq]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg
        (mul_pos ha (Complex.normSq_pos.mpr h0))
        (mul_nonneg (le_of_lt hb) (Complex.normSq_nonneg _))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt ha) (Complex.normSq_nonneg _))
        (mul_pos hb (Complex.normSq_pos.mpr h1))

/-- Exact partial trace of the symmetric-subspace single-intertwiner branch on `diag(a, b)`:
`Tr₂(V_Sym2 piSym2(diag(a, b)) V_Sym2ᴴ) = diag(a² + ab/2, ab/2 + b²)`. -/
theorem singleSector_partialTrace_diag (a b : ℝ) :
    partialTraceRight (V_Sym2 * piSym2 (diag2 a b) * V_Sym2ᴴ) =
      diag2 (a ^ 2 + a * b / 2) (a * b / 2 + b ^ 2) := by
  have hproj : V_Sym2 * piSym2 (diag2 a b) * V_Sym2ᴴ =
      (diag2 a b ⊗ₘ diag2 a b) * (V_Sym2 * V_Sym2ᴴ) := by
    calc V_Sym2 * piSym2 (diag2 a b) * V_Sym2ᴴ
        = (V_Sym2 * piSym2 (diag2 a b)) * V_Sym2ᴴ := by simp [Matrix.mul_assoc]
      _ = ((diag2 a b ⊗ₘ diag2 a b) * V_Sym2) * V_Sym2ᴴ := by rw [← piSym2_intertwine]
      _ = (diag2 a b ⊗ₘ diag2 a b) * (V_Sym2 * V_Sym2ᴴ) := by simp [Matrix.mul_assoc]
  rw [hproj]
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, conjTranspose_apply, tensorProd_apply]
  fin_cases i <;> fin_cases j
  all_goals simp [diag2, V_Sym2]
  all_goals ring_nf
  all_goals rw [invSqrt2_sq]

/-- Exact proportionality characterization: for `a > 0, b > 0`, the single-intertwiner
symmetric-branch partial trace is a scalar multiple of `diag(a, b)` **if and only if** `a = b`. -/
theorem singleSector_partialTrace_proportional_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ c : ℂ, partialTraceRight (V_Sym2 * piSym2 (diag2 a b) * V_Sym2ᴴ) = c • diag2 a b) ↔
      a = b := by
  rw [singleSector_partialTrace_diag]
  constructor
  · rintro ⟨c, hc⟩
    have h00 := congr_fun (congr_fun hc 0) 0
    have h11 := congr_fun (congr_fun hc 1) 1
    simp only [diag2, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul] at h00 h11
    have hcross : (((a ^ 2 + a * b / 2) * b - (a * b / 2 + b ^ 2) * a : ℝ) : ℂ) = 0 := by
      calc (((a ^ 2 + a * b / 2) * b - (a * b / 2 + b ^ 2) * a : ℝ) : ℂ)
          = (((a ^ 2 + a * b / 2 : ℝ) : ℂ)) * (b : ℂ) -
              (((a * b / 2 + b ^ 2 : ℝ) : ℂ)) * (a : ℂ) := by push_cast; ring
        _ = (c * (a : ℂ)) * (b : ℂ) - (c * (b : ℂ)) * (a : ℂ) := by rw [h00, h11]
        _ = 0 := by ring
    have hreal : (a ^ 2 + a * b / 2) * b - (a * b / 2 + b ^ 2) * a = 0 :=
      Complex.ofReal_eq_zero.mp hcross
    have hfac : a * b * (a - b) = 0 := by linarith
    have hab_ne : a * b ≠ 0 := ne_of_gt (mul_pos ha hb)
    have hsub : a - b = 0 := (mul_eq_zero.mp hfac).resolve_left hab_ne
    linarith
  · rintro rfl
    refine ⟨(((3 * a / 2 : ℝ) : ℂ)), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [diag2]
    all_goals ring

/-- Explicit benchmark distortion at `P = diag(2, 1)`: the symmetric single-sector partial trace
equals `diag(5, 2)`, whose ratio `5 / 2 ≠ 2 / 1` precludes any scalar proportionality to `P`. -/
theorem singleSector_partialTrace_two_one_distortion :
    partialTraceRight (V_Sym2 * piSym2 (diag2 2 1) * V_Sym2ᴴ) = diag2 5 2 ∧
      ((5 : ℝ) / 2 ≠ 2 / 1) ∧
      ¬∃ c : ℂ, partialTraceRight (V_Sym2 * piSym2 (diag2 2 1) * V_Sym2ᴴ) = c • diag2 2 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [singleSector_partialTrace_diag]
    congr 1 <;> norm_num
  · rw [singleSector_partialTrace_proportional_iff (by norm_num) (by norm_num)]
    norm_num

/-- Exact partial trace of the complementary antisymmetric singlet branch on `diag(a, b)`:
`Tr₂(V_Alt2 piAlt2(diag(a, b)) V_Alt2ᴴ) = diag(ab/2, ab/2)`. -/
theorem antisymSector_partialTrace_diag (a b : ℝ) :
    partialTraceRight (V_Alt2 * piAlt2 (diag2 a b) * V_Alt2ᴴ) =
      diag2 (a * b / 2) (a * b / 2) := by
  rw [piAlt2_eq_det]
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
    conjTranspose_apply, Matrix.det_fin_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  all_goals simp [diag2, V_Alt2]
  all_goals ring_nf
  all_goals rw [invSqrt2_sq]
  all_goals ring

/-- Exact two-branch tensor decomposition for every `X ∈ M₂(ℂ)`:
`V_Sym2 piSym2(X) V_Sym2ᴴ + V_Alt2 piAlt2(X) V_Alt2ᴴ = X ⊗ X`. -/
theorem fullSource_twoBranch_tensor_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    V_Sym2 * piSym2 X * V_Sym2ᴴ + V_Alt2 * piAlt2 X * V_Alt2ᴴ = X ⊗ₘ X := by
  calc V_Sym2 * piSym2 X * V_Sym2ᴴ + V_Alt2 * piAlt2 X * V_Alt2ᴴ
      = ((X ⊗ₘ X) * V_Sym2) * V_Sym2ᴴ + ((X ⊗ₘ X) * V_Alt2) * V_Alt2ᴴ := by
          rw [← piSym2_intertwine, ← piAlt2_intertwine]
    _ = (X ⊗ₘ X) * (V_Sym2 * V_Sym2ᴴ + V_Alt2 * V_Alt2ᴴ) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = X ⊗ₘ X := by rw [V_Sym2_Alt2_complete, Matrix.mul_one]

/-- Restoring the antisymmetric singlet branch alongside `Sym²(ℂ²)` recovers the exact
undistorted partial trace `Tr₂(X ⊗ X) = (Tr X) X` universally for **every** `X ∈ M₂(ℂ)`. -/
theorem fullSource_twoBranch_partialTrace_recovery (X : Matrix (Fin 2) (Fin 2) ℂ) :
    partialTraceRight (V_Sym2 * piSym2 X * V_Sym2ᴴ + V_Alt2 * piAlt2 X * V_Alt2ᴴ) =
      partialTraceRight (X ⊗ₘ X) ∧
    partialTraceRight (X ⊗ₘ X) = X.trace • X := by
  refine ⟨by rw [fullSource_twoBranch_tensor_eq], partialTraceRight_tensorProd X X⟩

/-! ## 4. Seven Positive-Definite `2 × 2` Witness Matrices and Exact Dual Obstruction -/

/-- Witness positive-definite matrix `X₀ = [[2, 1], [1, 2]]` (eigenvalues `3, 1`). -/
def X0 : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]

/-- Witness positive-definite matrix `X₁ = [[2, i], [-i, 2]]` (eigenvalues `3, 1`). -/
def X1 : Matrix (Fin 2) (Fin 2) ℂ := !![2, Complex.I; -Complex.I, 2]

/-- Witness positive-definite matrix `X₂ = [[2, -1], [-1, 2]]` (eigenvalues `3, 1`). -/
def X2 : Matrix (Fin 2) (Fin 2) ℂ := !![2, -1; -1, 2]

/-- Witness positive-definite matrix `X₃ = [[2, -i], [i, 2]]` (eigenvalues `3, 1`). -/
def X3 : Matrix (Fin 2) (Fin 2) ℂ := !![2, -Complex.I; Complex.I, 2]

/-- Witness positive-definite diagonal matrix `D₁ = diag(2, 2)`. -/
def D1 : Matrix (Fin 2) (Fin 2) ℂ := diag2 2 2

/-- Witness positive-definite diagonal matrix `D₂ = diag(3, 1)`. -/
def D2 : Matrix (Fin 2) (Fin 2) ℂ := diag2 3 1

/-- Witness positive-definite diagonal matrix `D₃ = diag(1, 3)`. -/
def D3 : Matrix (Fin 2) (Fin 2) ℂ := diag2 1 3

/-- Sum-of-squares positivity criterion for `2 × 2` Hermitian matrices `[[2, z], [z*, 2]]`
with `|z|² = 1`: `<v, A v> = |v₀|² + |v₁|² + |v₀ + z v₁|² > 0` for every `v ≠ 0`. -/
lemma isPosDef_two_diag_unitOffDiag {z : ℂ} (hz : Complex.normSq z = 1) :
    IsPosDef !![2, z; star z, 2] := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, z; star z, 2]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hz_sq : z.re * z.re + z.im * z.im = 1 := by
      simpa [Complex.normSq_apply] using hz
    have hquad : (star v ⬝ᵥ A.mulVec v).re =
        Complex.normSq (v 0) + Complex.normSq (v 1) + Complex.normSq (v 0 + z * v 1) := by
      simp only [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
      norm_num
      linear_combination -((v 1).re * (v 1).re + (v 1).im * (v 1).im) * hz_sq
    rw [hquad]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext i
      fin_cases i
      · exact hboth.1
      · exact hboth.2
    have hsum_pos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h0) (Complex.normSq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h1)
    exact add_pos_of_pos_of_nonneg hsum_pos (Complex.normSq_nonneg _)

theorem X0_isPosDef : IsPosDef X0 := by
  have h := isPosDef_two_diag_unitOffDiag (z := 1) (by simp)
  simpa [X0] using h

theorem X1_isPosDef : IsPosDef X1 := by
  have h := isPosDef_two_diag_unitOffDiag (z := Complex.I) (by simp)
  simpa [X1] using h

theorem X2_isPosDef : IsPosDef X2 := by
  have h := isPosDef_two_diag_unitOffDiag (z := -1) (by simp)
  simpa [X2] using h

theorem X3_isPosDef : IsPosDef X3 := by
  have h := isPosDef_two_diag_unitOffDiag (z := -Complex.I) (by simp)
  simpa [X3] using h

theorem D1_isPosDef : IsPosDef D1 := diag2_isPosDef (by norm_num) (by norm_num)

theorem D2_isPosDef : IsPosDef D2 := diag2_isPosDef (by norm_num) (by norm_num)

theorem D3_isPosDef : IsPosDef D3 := diag2_isPosDef (by norm_num) (by norm_num)

/-- Collective strict positive-definiteness certificate for all seven witness matrices. -/
theorem sevenWitnesses_all_isPosDef :
    IsPosDef X0 ∧ IsPosDef X1 ∧ IsPosDef X2 ∧ IsPosDef X3 ∧
      IsPosDef D1 ∧ IsPosDef D2 ∧ IsPosDef D3 :=
  ⟨X0_isPosDef, X1_isPosDef, X2_isPosDef, X3_isPosDef,
    D1_isPosDef, D2_isPosDef, D3_isPosDef⟩

/-- Left-hand four-point average on `Sym²(ℂ²)` equals `diag(4, 5, 4)` in `M₃(ℂ)`. -/
theorem sevenWitness_piSym2_lhs :
    ((1 : ℂ) / 4) • (piSym2 X0 + piSym2 X1 + piSym2 X2 + piSym2 X3) =
      Matrix.diagonal ![(4 : ℂ), 5, 4] := by
  ext i j
  simp only [piSym2, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
    conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, tensorProd_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j
  all_goals simp [V_Sym2, X0, X1, X2, X3]
  all_goals ring_nf
  rw [invSqrt2_sq]
  norm_num

/-- Right-hand three-point diagonal combination on `Sym²(ℂ²)` also equals `diag(4, 5, 4)` in `M₃(ℂ)`. -/
theorem sevenWitness_piSym2_rhs :
    ((13 : ℂ) / 8) • piSym2 D1 - ((1 : ℂ) / 4) • piSym2 D2 - ((1 : ℂ) / 4) • piSym2 D3 =
      Matrix.diagonal ![(4 : ℂ), 5, 4] := by
  ext i j
  simp only [piSym2, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, tensorProd_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j
  all_goals simp [V_Sym2, D1, D2, D3, diag2]
  all_goals ring_nf
  rw [invSqrt2_sq]
  norm_num

/-- Exact `M₃(ℂ)` collision identity between the off-diagonal phase average and the diagonal
signed combination on `Sym²(ℂ²)`. -/
theorem sevenWitness_piSym2_collision :
    ((1 : ℂ) / 4) • (piSym2 X0 + piSym2 X1 + piSym2 X2 + piSym2 X3) =
      ((13 : ℂ) / 8) • piSym2 D1 - ((1 : ℂ) / 4) • piSym2 D2 - ((1 : ℂ) / 4) • piSym2 D3 := by
  rw [sevenWitness_piSym2_lhs, sevenWitness_piSym2_rhs]

/-- Antisymmetric singlet determinant reading on the left-hand combination equals `3`. -/
theorem sevenWitness_det_lhs :
    ((1 : ℂ) / 4) * (X0.det + X1.det + X2.det + X3.det) = 3 := by
  simp only [X0, X1, X2, X3, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf
  simp [Complex.I_sq]
  norm_num

/-- Antisymmetric singlet determinant reading on the right-hand combination equals `5`. -/
theorem sevenWitness_det_rhs :
    ((13 : ℂ) / 8) * D1.det - ((1 : ℂ) / 4) * D2.det - ((1 : ℂ) / 4) * D3.det = 5 := by
  simp [D1, D2, D3, diag2]
  norm_num

theorem sevenWitness_det_mismatch :
    ((1 : ℂ) / 4) * (X0.det + X1.det + X2.det + X3.det) ≠
      ((13 : ℂ) / 8) * D1.det - ((1 : ℂ) / 4) * D2.det - ((1 : ℂ) / 4) * D3.det := by
  rw [sevenWitness_det_lhs, sevenWitness_det_rhs]
  norm_num

/-! ## 5. Unconditional Fixed-Source Linear and Completely Positive Impossibility Theorems -/

/-- **No-Go Theorem 1 (Determinant Linear Extraction Impossibility)**:
For any nonzero scalar `s ∈ ℂ`, no `ℂ`-linear functional `L : M₃(ℂ) →ₗ[ℂ] ℂ` can satisfy
`L(piSym2(X)) = s * det(X)` for all strictly positive-definite `2 × 2` matrices `X ≻ 0`. -/
theorem no_linear_det_extraction_on_posDef {s : ℂ} (hs : s ≠ 0) :
    ¬∃ L : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ,
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → L (piSym2 X) = s * X.det := by
  rintro ⟨L, hL⟩
  have hcoll := congr_arg L sevenWitness_piSym2_collision
  simp only [map_smul, map_add, map_sub, smul_eq_mul,
    hL X0 X0_isPosDef, hL X1 X1_isPosDef, hL X2 X2_isPosDef, hL X3 X3_isPosDef,
    hL D1 D1_isPosDef, hL D2 D2_isPosDef, hL D3 D3_isPosDef] at hcoll
  have h35 : s * 3 = s * 5 := by
    calc s * 3 = s * (((1 : ℂ) / 4) * (X0.det + X1.det + X2.det + X3.det)) := by
          rw [sevenWitness_det_lhs]
      _ = (1 / 4) * (s * X0.det + s * X1.det + s * X2.det + s * X3.det) := by ring
      _ = (13 / 8) * (s * D1.det) - (1 / 4) * (s * D2.det) - (1 / 4) * (s * D3.det) := hcoll
      _ = s * (((13 : ℂ) / 8) * D1.det - ((1 : ℂ) / 4) * D2.det - ((1 : ℂ) / 4) * D3.det) := by
          ring
      _ = s * 5 := by rw [sevenWitness_det_rhs]
  have hdiff : s * (3 - 5) = 0 := by linear_combination h35
  have hne : (3 : ℂ) - 5 ≠ 0 := by norm_num
  exact hs ((mul_eq_zero.mp hdiff).resolve_right hne)

/-- **No-Go Theorem 2 (Determinant Kraus-CP Extraction Impossibility)**:
For any nonzero `s ∈ ℂ`, no finite-Kraus completely positive map `Φ : KrausCPMap (Fin 3) (Fin 1)`
can extract `s • piAlt2(X) = (s * det(X)) • I₁` from `piSym2(X)` on the positive-definite cone. -/
theorem no_krausCP_det_extraction_on_posDef {s : ℂ} (hs : s ≠ 0) :
    ¬∃ Φ : KrausCPMap (Fin 3) (Fin 1),
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → Φ.apply (piSym2 X) = s • piAlt2 X := by
  rintro ⟨Φ, hΦ⟩
  apply no_linear_det_extraction_on_posDef hs
  let proj00 : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨proj00.comp Φ.toLinearMap, fun X hX => ?_⟩
  change (Φ.apply (piSym2 X)) 0 0 = s * X.det
  rw [hΦ X hX, piAlt2_eq_det]
  simp

/-- **No-Go Theorem 3 (Full Two-Qubit Tensor Linear Extraction Impossibility on `Fin 2 × Fin 2`)**:
For any nonzero `s ∈ ℂ`, no `ℂ`-linear map `B : M₃(ℂ) →ₗ[ℂ] M_{Fin 2 × Fin 2}(ℂ)` can satisfy
`B(piSym2(X)) = s • (X ⊗ X)` for all strictly positive-definite `2 × 2` Hermitian matrices `X ≻ 0`. -/
theorem no_linear_fullTensor_extraction_on_posDef {s : ℂ} (hs : s ≠ 0) :
    ¬∃ B : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → B (piSym2 X) = s • (X ⊗ₘ X) := by
  rintro ⟨B, hB⟩
  apply no_linear_det_extraction_on_posDef hs
  let singletReadout : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Z => (V_Alt2ᴴ * Z * V_Alt2) 0 0
      map_add' := fun Z₁ Z₂ => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Z => by simp [Matrix.mul_smul, Matrix.smul_mul] }
  refine ⟨singletReadout.comp B, fun X hX => ?_⟩
  change (V_Alt2ᴴ * B (piSym2 X) * V_Alt2) 0 0 = s * X.det
  rw [hB X hX, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    piAlt2_entry_eq_det]

/-- **No-Go Theorem 4 (Full Two-Qubit Tensor Kraus-CP Extraction Impossibility on `Fin 2 × Fin 2`)**:
For any nonzero `s ∈ ℂ`, no finite-Kraus completely positive map
`Φ : KrausCPMap (Fin 3) (Fin 2 × Fin 2)` can satisfy `Φ(piSym2(X)) = s • (X ⊗ X)`
across all strictly positive-definite `2 × 2` Hermitian matrices `X ≻ 0`. -/
theorem no_krausCP_fullTensor_extraction_on_posDef {s : ℂ} (hs : s ≠ 0) :
    ¬∃ Φ : KrausCPMap (Fin 3) (Fin 2 × Fin 2),
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → Φ.apply (piSym2 X) = s • (X ⊗ₘ X) := by
  rintro ⟨Φ, hΦ⟩
  exact no_linear_fullTensor_extraction_on_posDef hs ⟨Φ.toLinearMap, hΦ⟩

/-- Equivalent `M₃(ℂ) → M₄(ℂ)` linear impossibility under canonical `Fin 4` reindexing. -/
theorem no_linear_fullTensor_extraction_fin4_on_posDef {s : ℂ} (hs : s ≠ 0) :
    ¬∃ B : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → B (piSym2 X) = s • tensorSqFin4 X := by
  rintro ⟨B, hB⟩
  apply no_linear_fullTensor_extraction_on_posDef hs
  let unReindex : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    { toFun := fun Z => Matrix.reindex twoQubitEquivFin4.symm twoQubitEquivFin4.symm Z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨unReindex.comp B, fun X hX => ?_⟩
  change Matrix.reindex twoQubitEquivFin4.symm twoQubitEquivFin4.symm (B (piSym2 X)) = s • (X ⊗ₘ X)
  rw [hB X hX]
  ext p q
  simp [tensorSqFin4]

/-- Equivalent `KrausCPMap (Fin 3) (Fin 4)` impossibility under canonical `Fin 4` reindexing. -/
theorem no_krausCP_fullTensor_extraction_fin4_on_posDef {s : ℂ} (hs : s ≠ 0) :
    ¬∃ Φ : KrausCPMap (Fin 3) (Fin 4),
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsPosDef X → Φ.apply (piSym2 X) = s • tensorSqFin4 X := by
  rintro ⟨Φ, hΦ⟩
  exact no_linear_fullTensor_extraction_fin4_on_posDef hs ⟨Φ.toLinearMap, hΦ⟩

end SchurWeylBlock.SingleSectorObstruction

end
