module

public import SchurWeylBlock.Basic
public import SchurWeylBlock.SingleSectorObstruction
public import SchurWeylBlock.FullSourceEquivariantBlockCP
public import SchurWeylBlock.GL3SchurMultiplicity

/-!
# Pillar III: Concrete `GL₂` (`9D → 8D`) Non-Commuting Two-Sector Extraction and `GL₃` Strict Multiplicity Positivity

This module completes Pillar III by combining the explicit `GL₂` two-copy symmetric-square
extraction instance `(Sym² ℂ²)^{⊗ 2} → Sym³ ℂ² ⊗ ℂ²` (`9D → 8D`) with the `GL₃` `(Sym² ℂ³)^{⊗ 3}`
full-partition Schur multiplicity positivity theorem (`SchurWeylBlock.GL3SchurMultiplicity`):

1. **Four-Dimensional Symmetric-Cube Representation `piSym3 : M₂(ℂ) → M₄(ℂ)`**:
   - Constructed genuinely from the three-qubit orthonormal symmetric basis
     `|000⟩, (|001⟩+|010⟩+|100⟩)/√3, (|011⟩+|101⟩+|110⟩)/√3, |111⟩` via `V_Sym3`;
   - Satisfies `V_Sym3ᴴ V_Sym3 = I₄`, `((X ⊗ X) ⊗ X) V_Sym3 = V_Sym3 piSym3(X)`,
     multiplicativity `piSym3(X Y) = piSym3(X) piSym3(Y)`, and preservation of `IsHermitian`,
     `IsPSD`, and `IsPosDef`.
2. **Explicit `9D → 8D` Clebsch–Gordan Isometries and Pillar II Instantiation**:
   - Active sectors `β₁ = (4, 0)` (`5`-dimensional, `N = 1, l = 1`) and `β₂ = (3, 1)`
     (`3`-dimensional, `N = 1, l = 1`), plus the `1`-dimensional dark sector `(2, 2)` spanned
     by the orthonormal singlet vector `Psi_22`;
   - Explicit orthonormal source intertwiners `J_40, J_31` (`J_40 J_40ᴴ + J_31 J_31ᴴ + Psi_22 Psi_22ᴴ = I₉`)
     and complete target CG intertwiners `W_40, W_31` (`W_40 W_40ᴴ + W_31 W_31ᴴ = I₈`);
   - Unconditional instantiation `gl2NineToEightData : EquivariantBlockExtractionData` at full
     unit dominance bound `s = 1, η = 1`: a 2-Kraus completely positive map `B_9to8` (together with its
     `Fin 9 → Fin 8` reindexed form `gl2NineToEightCP_fin9_fin8`) simultaneously maps
     `piSym2(X) ⊗ piSym2(X) ↦ piSym3(X) ⊗ X` for **every** pair `(P, Q)` of `2 × 2` matrices,
     with exact adjoint effect `B_9to8*(I₈) = I₉ - Psi_22 Psi_22ᴴ ≼ I₉`;
   - Explicit strictly positive-definite, **strictly non-commuting** witness pair `(P₀, Q₀)`
     (`P₀ = diag(3, 1)`, `Q₀ = [[2, 1], [1, 2]]`, `[P₀, Q₀] ≠ 0`) verifying non-vacuity and
     commutativity preservation at `Q₀`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SchurWeylBlock.ConcreteGL2AndGL3

open Matrix BigOperators SchurWeylBlock
open SchurWeylBlock.SingleSectorObstruction
open SchurWeylBlock.FullSourceEquivariantCP
open SchurWeylBlock.ConcreteSchurMultiplicity
open scoped ComplexConjugate

/-! ## 1. Rationalized Radical Amplitudes in `ℚ(√2, √3) ⊂ ℂ` -/

/-- Complex embedding of `√3`. -/
def sqrt3C : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

/-- Normalized amplitude `1 / √3 = √3 / 3` in `ℂ`. -/
def invSqrt3 : ℂ := sqrt3C / 3

/-- Normalized amplitude `√3 / 2` in `ℂ`. -/
def sqrt3Div2 : ℂ := sqrt3C / 2

/-- Normalized amplitude `1 / √6 = (√2 * √3) / 6` in `ℂ`. -/
def invSqrt6 : ℂ := (sqrt2C * sqrt3C) / 6

/-- Normalized amplitude `√(2 / 3) = (√2 * √3) / 3` in `ℂ`. -/
def sqrt2Div3 : ℂ := (sqrt2C * sqrt3C) / 3

lemma sqrt2C_cube : sqrt2C ^ 3 = 2 * sqrt2C := by
  calc sqrt2C ^ 3 = sqrt2C ^ 2 * sqrt2C := by ring
    _ = 2 * sqrt2C := by rw [sqrt2C_sq]

lemma sqrt2C_fourth : sqrt2C ^ 4 = 4 := by
  calc sqrt2C ^ 4 = (sqrt2C ^ 2) ^ 2 := by ring
    _ = 2 ^ 2 := by rw [sqrt2C_sq]
    _ = 4 := by norm_num

lemma sqrt3C_sq : sqrt3C ^ 2 = 3 := by
  dsimp [sqrt3C]
  norm_cast
  exact Real.sq_sqrt (by norm_num)

lemma sqrt3C_cube : sqrt3C ^ 3 = 3 * sqrt3C := by
  calc sqrt3C ^ 3 = sqrt3C ^ 2 * sqrt3C := by ring
    _ = 3 * sqrt3C := by rw [sqrt3C_sq]

lemma sqrt3C_fourth : sqrt3C ^ 4 = 9 := by
  calc sqrt3C ^ 4 = (sqrt3C ^ 2) ^ 2 := by ring
    _ = 3 ^ 2 := by rw [sqrt3C_sq]
    _ = 9 := by norm_num

@[simp]
lemma star_sqrt3C : star sqrt3C = sqrt3C := by simp [sqrt3C]

@[simp]
lemma conj_sqrt3C : starRingEnd ℂ sqrt3C = sqrt3C := by simp [sqrt3C]

@[simp]
lemma conj_invSqrt3 : starRingEnd ℂ invSqrt3 = invSqrt3 := by
  dsimp [invSqrt3]; rw [map_div₀, conj_sqrt3C, map_ofNat]

@[simp]
lemma conj_sqrt3Div2 : starRingEnd ℂ sqrt3Div2 = sqrt3Div2 := by
  dsimp [sqrt3Div2]; rw [map_div₀, conj_sqrt3C, map_ofNat]

@[simp]
lemma conj_invSqrt6 : starRingEnd ℂ invSqrt6 = invSqrt6 := by
  dsimp [invSqrt6]; rw [map_div₀, map_mul, conj_sqrt2C, conj_sqrt3C, map_ofNat]

@[simp]
lemma conj_sqrt2Div3 : starRingEnd ℂ sqrt2Div3 = sqrt2Div3 := by
  dsimp [sqrt2Div3]; rw [map_div₀, map_mul, conj_sqrt2C, conj_sqrt3C, map_ofNat]

/-! ## 2. Closed-Form `piSym2` Matrix and Four-Dimensional Symmetric Cube `piSym3` -/

/-- Explicit `3 × 3` entry formula for `piSym2 X`. -/
lemma piSym2_explicit (X : Matrix (Fin 2) (Fin 2) ℂ) :
    piSym2 X =
      !![X 0 0 ^ 2, sqrt2C * X 0 0 * X 0 1, X 0 1 ^ 2;
         sqrt2C * X 0 0 * X 1 0, X 0 0 * X 1 1 + X 0 1 * X 1 0, sqrt2C * X 0 1 * X 1 1;
         X 1 0 ^ 2, sqrt2C * X 1 0 * X 1 1, X 1 1 ^ 2] := by
  ext i j
  simp only [piSym2, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, tensorProd_apply]
  fin_cases i <;> fin_cases j
  all_goals simp [V_Sym2, invSqrt2]
  all_goals ring_nf
  simp only [sqrt2C_sq]
  ring

/-- Three-qubit orthonormal symmetric-cube embedding `V_Sym3 : ℂ⁴ → (ℂ² ⊗ ℂ²) ⊗ ℂ²`
with columns `|000⟩`, `(|001⟩+|010⟩+|100⟩)/√3`, `(|011⟩+|101⟩+|110⟩)/√3`, and `|111⟩`. -/
def V_Sym3 : Matrix ((Fin 2 × Fin 2) × Fin 2) (Fin 4) ℂ :=
  fun q k =>
    let b0 := q.1.1
    let b1 := q.1.2
    let b2 := q.2
    if b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ k = 0 then 1
    else if ((b0 = 0 ∧ b1 = 0 ∧ b2 = 1) ∨ (b0 = 0 ∧ b1 = 1 ∧ b2 = 0) ∨
             (b0 = 1 ∧ b1 = 0 ∧ b2 = 0)) ∧ k = 1 then invSqrt3
    else if ((b0 = 0 ∧ b1 = 1 ∧ b2 = 1) ∨ (b0 = 1 ∧ b1 = 0 ∧ b2 = 1) ∨
             (b0 = 1 ∧ b1 = 1 ∧ b2 = 0)) ∧ k = 2 then invSqrt3
    else if b0 = 1 ∧ b1 = 1 ∧ b2 = 1 ∧ k = 3 then 1
    else 0

theorem V_Sym3_isometry : V_Sym3ᴴ * V_Sym3 = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  all_goals simp [V_Sym3]
  all_goals dsimp only [invSqrt3]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq]
  all_goals norm_num

/-- Genuine `4 × 4` symmetric-cube matrix representation
`π_{Sym³}(X) = V_Sym3ᴴ ((X ⊗ X) ⊗ X) V_Sym3 ∈ M₄(ℂ)`. -/
def piSym3 (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  V_Sym3ᴴ * ((X ⊗ₘ X) ⊗ₘ X) * V_Sym3

/-- Explicit `4 × 4` polynomial formula for `piSym3 X`. -/
lemma piSym3_explicit (X : Matrix (Fin 2) (Fin 2) ℂ) :
    piSym3 X =
      let a := X 0 0; let b := X 0 1; let c := X 1 0; let d := X 1 1
      !![a ^ 3, sqrt3C * a ^ 2 * b, sqrt3C * a * b ^ 2, b ^ 3;
         sqrt3C * a ^ 2 * c, a ^ 2 * d + 2 * a * b * c, b ^ 2 * c + 2 * a * b * d, sqrt3C * b ^ 2 * d;
         sqrt3C * a * c ^ 2, b * c ^ 2 + 2 * a * c * d, a * d ^ 2 + 2 * b * c * d, sqrt3C * b * d ^ 2;
         c ^ 3, sqrt3C * c ^ 2 * d, sqrt3C * c * d ^ 2, d ^ 3] := by
  ext i j
  simp only [piSym3, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, tensorProd_apply]
  fin_cases i <;> fin_cases j
  all_goals simp [V_Sym3, invSqrt3]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq]
  all_goals ring

theorem piSym3_intertwine (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((X ⊗ₘ X) ⊗ₘ X) * V_Sym3 = V_Sym3 * piSym3 X := by
  rw [piSym3_explicit]
  ext ⟨⟨b0, b1⟩, b2⟩ k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four,
    tensorProd_apply]
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases k
  all_goals simp [V_Sym3, invSqrt3]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq]
  all_goals ring

theorem piSym3_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    piSym3 (X * Y) = piSym3 X * piSym3 Y := by
  calc piSym3 (X * Y)
      = V_Sym3ᴴ * (((X ⊗ₘ X) ⊗ₘ X) * (((Y ⊗ₘ Y) ⊗ₘ Y) * V_Sym3)) := by
          dsimp [piSym3]
          rw [← tensorProd_mul, ← tensorProd_mul]
          simp only [Matrix.mul_assoc]
    _ = V_Sym3ᴴ * (((X ⊗ₘ X) ⊗ₘ X) * (V_Sym3 * piSym3 Y)) := by rw [piSym3_intertwine]
    _ = piSym3 X * piSym3 Y := by dsimp [piSym3]; simp only [Matrix.mul_assoc]

theorem piSym3_isHermitian {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    (piSym3 X).IsHermitian := by
  dsimp [piSym3, Matrix.IsHermitian]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, tensorProd_conjTranspose,
    hX.eq, Matrix.mul_assoc]

theorem piSym3_isPSD {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsPSD X) :
    IsPSD (piSym3 X) :=
  ((hX.tensorProd hX).tensorProd hX).conjTranspose_mul_mul V_Sym3

theorem piSym3_isPosDef {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsPosDef X) :
    IsPosDef (piSym3 X) :=
  ((hX.tensorProd hX).tensorProd hX).conjTranspose_mul_mul_of_isometry V_Sym3_isometry

/-! ## 3. Explicit `GL₂` (`9D → 8D`) Source and Target Clebsch–Gordan Isometries -/

/-- Source intertwiner `J_{(4,0)} : ℂ⁵ → Sym²(ℂ²) ⊗ Sym²(ℂ²)` onto the `5`-dimensional
symmetric fourth-power sector `(4, 0)`. -/
def J_40 : Matrix (Fin 3 × Fin 3) (Fin 5) ℂ :=
  fun p k =>
    if p.1 = 0 ∧ p.2 = 0 ∧ k = 0 then 1
    else if ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)) ∧ k = 1 then invSqrt2
    else if ((p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0)) ∧ k = 2 then invSqrt6
    else if p.1 = 1 ∧ p.2 = 1 ∧ k = 2 then sqrt2Div3
    else if ((p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1)) ∧ k = 3 then invSqrt2
    else if p.1 = 2 ∧ p.2 = 2 ∧ k = 4 then 1
    else 0

/-- Source intertwiner `J_{(3,1)} : ℂ³ → Sym²(ℂ²) ⊗ Sym²(ℂ²)` onto the `3`-dimensional
twisted triplet sector `(3, 1)` (`det ⊗ Sym²`). -/
def J_31 : Matrix (Fin 3 × Fin 3) (Fin 3) ℂ :=
  fun p k =>
    if p.1 = 0 ∧ p.2 = 1 ∧ k = 0 then invSqrt2
    else if p.1 = 1 ∧ p.2 = 0 ∧ k = 0 then -invSqrt2
    else if p.1 = 0 ∧ p.2 = 2 ∧ k = 1 then invSqrt2
    else if p.1 = 2 ∧ p.2 = 0 ∧ k = 1 then -invSqrt2
    else if p.1 = 1 ∧ p.2 = 2 ∧ k = 2 then invSqrt2
    else if p.1 = 2 ∧ p.2 = 1 ∧ k = 2 then -invSqrt2
    else 0

/-- Orthonormal singlet vector `Ψ_{(2,2)} : ℂ¹ → Sym²(ℂ²) ⊗ Sym²(ℂ²)` spanning the
`1`-dimensional dark sector `(2, 2)` (`det²`). -/
def Psi_22 : Matrix (Fin 3 × Fin 3) (Fin 1) ℂ :=
  fun p _ =>
    if (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0) then invSqrt3
    else if p.1 = 1 ∧ p.2 = 1 then -invSqrt3
    else 0

/-- Target CG intertwiner `W_{(4,0)} : ℂ⁵ → Sym³(ℂ²) ⊗ ℂ²` onto sector `(4, 0)`. -/
def W_40 : Matrix (Fin 4 × Fin 2) (Fin 5) ℂ :=
  fun p k =>
    if p.1 = 0 ∧ p.2 = 0 ∧ k = 0 then 1
    else if p.1 = 0 ∧ p.2 = 1 ∧ k = 1 then (1 : ℂ) / 2
    else if p.1 = 1 ∧ p.2 = 0 ∧ k = 1 then sqrt3Div2
    else if ((p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 0)) ∧ k = 2 then invSqrt2
    else if p.1 = 2 ∧ p.2 = 1 ∧ k = 3 then sqrt3Div2
    else if p.1 = 3 ∧ p.2 = 0 ∧ k = 3 then (1 : ℂ) / 2
    else if p.1 = 3 ∧ p.2 = 1 ∧ k = 4 then 1
    else 0

/-- Target CG intertwiner `W_{(3,1)} : ℂ³ → Sym³(ℂ²) ⊗ ℂ²` onto sector `(3, 1)`. -/
def W_31 : Matrix (Fin 4 × Fin 2) (Fin 3) ℂ :=
  fun p k =>
    if p.1 = 0 ∧ p.2 = 1 ∧ k = 0 then sqrt3Div2
    else if p.1 = 1 ∧ p.2 = 0 ∧ k = 0 then -((1 : ℂ) / 2)
    else if p.1 = 1 ∧ p.2 = 1 ∧ k = 1 then invSqrt2
    else if p.1 = 2 ∧ p.2 = 0 ∧ k = 1 then -invSqrt2
    else if p.1 = 2 ∧ p.2 = 1 ∧ k = 2 then (1 : ℂ) / 2
    else if p.1 = 3 ∧ p.2 = 0 ∧ k = 2 then -sqrt3Div2
    else 0

theorem J_40_isometry : J_40ᴴ * J_40 = (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  all_goals simp [J_40]
  all_goals dsimp only [invSqrt2, invSqrt6, sqrt2Div3]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq, sqrt3C_sq]
  all_goals norm_num

theorem J_31_isometry : J_31ᴴ * J_31 = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  all_goals simp [J_31]
  all_goals dsimp only [invSqrt2]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq]
  all_goals norm_num

theorem Psi_22_isometry : Psi_22ᴴ * Psi_22 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp [Psi_22]
  dsimp only [invSqrt3]
  ring_nf
  rw [sqrt3C_sq]
  norm_num

theorem J_40_orth_J_31 : J_40ᴴ * J_31 = (0 : Matrix (Fin 5) (Fin 3) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  all_goals simp [J_40, J_31]

theorem J_31_orth_J_40 : J_31ᴴ * J_40 = (0 : Matrix (Fin 3) (Fin 5) ℂ) := by
  have h := congr_arg conjTranspose J_40_orth_J_31
  simpa [conjTranspose_mul, conjTranspose_conjTranspose] using h

theorem J_40_orth_Psi_22 : J_40ᴴ * Psi_22 = (0 : Matrix (Fin 5) (Fin 1) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [J_40, Psi_22, invSqrt3, invSqrt6, sqrt2Div3]
  ring

theorem J_31_orth_Psi_22 : J_31ᴴ * Psi_22 = (0 : Matrix (Fin 3) (Fin 1) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  all_goals simp [J_31, Psi_22]

/-- Complete `9 = 5 + 3 + 1` orthogonal resolution of the source identity `I₉`. -/
theorem gl2_source_nine_complete :
    J_40 * J_40ᴴ + J_31 * J_31ᴴ + Psi_22 * Psi_22ᴴ =
      (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_one]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
  all_goals simp [J_40, J_31, Psi_22, Prod.ext_iff]
  all_goals dsimp only [invSqrt2, invSqrt3, invSqrt6, sqrt2Div3]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq, sqrt3C_sq]
  all_goals norm_num

theorem W_40_isometry : W_40ᴴ * W_40 = (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  all_goals simp [W_40]
  all_goals dsimp only [invSqrt2, sqrt3Div2]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq, sqrt3C_sq]
  all_goals norm_num

theorem W_31_isometry : W_31ᴴ * W_31 = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  all_goals simp [W_31]
  all_goals dsimp only [invSqrt2, sqrt3Div2]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq, sqrt3C_sq]
  all_goals norm_num

theorem W_40_orth_W_31 : W_40ᴴ * W_31 = (0 : Matrix (Fin 5) (Fin 3) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  all_goals simp [W_40, W_31]
  all_goals ring

theorem W_31_orth_W_40 : W_31ᴴ * W_40 = (0 : Matrix (Fin 3) (Fin 5) ℂ) := by
  have h := congr_arg conjTranspose W_40_orth_W_31
  simpa [conjTranspose_mul, conjTranspose_conjTranspose] using h

/-- Complete `8 = 5 + 3` orthogonal resolution of the target identity `I₈`. -/
theorem gl2_target_eight_complete :
    W_40 * W_40ᴴ + W_31 * W_31ᴴ =
      (1 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_five, Fin.sum_univ_three]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
  all_goals simp [W_40, W_31, Prod.ext_iff]
  all_goals dsimp only [invSqrt2, sqrt3Div2]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq, sqrt3C_sq]
  all_goals norm_num

/-! ## 4. Sector Representations `pi_40`, `pi_31` and Exact Source/Target Intertwining -/

/-- Explicit `5 × 5` representation matrix of `GL₂(ℂ)` on the `(4, 0)` (`Sym⁴`) sector. -/
def pi40 (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let a := X 0 0; let b := X 0 1; let c := X 1 0; let d := X 1 1
  let s6 := sqrt2C * sqrt3C
  !![a ^ 4, 2 * a ^ 3 * b, s6 * a ^ 2 * b ^ 2, 2 * a * b ^ 3, b ^ 4;
     2 * a ^ 3 * c, a ^ 3 * d + 3 * a ^ 2 * b * c, s6 * (a ^ 2 * b * d + a * b ^ 2 * c),
       3 * a * b ^ 2 * d + b ^ 3 * c, 2 * b ^ 3 * d;
     s6 * a ^ 2 * c ^ 2, s6 * (a ^ 2 * c * d + a * b * c ^ 2),
       a ^ 2 * d ^ 2 + 4 * a * b * c * d + b ^ 2 * c ^ 2,
       s6 * (a * b * d ^ 2 + b ^ 2 * c * d), s6 * b ^ 2 * d ^ 2;
     2 * a * c ^ 3, 3 * a * c ^ 2 * d + b * c ^ 3, s6 * (a * c * d ^ 2 + b * c ^ 2 * d),
       3 * b * c * d ^ 2 + a * d ^ 3, 2 * b * d ^ 3;
     c ^ 4, 2 * c ^ 3 * d, s6 * c ^ 2 * d ^ 2, 2 * c * d ^ 3, d ^ 4]

/-- Explicit `3 × 3` representation matrix of `GL₂(ℂ)` on the `(3, 1)` (`det ⊗ Sym²`) sector. -/
def pi31 (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  X.det • piSym2 X

theorem J_40_intertwine (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (piSym2 X ⊗ₘ piSym2 X) * J_40 = J_40 * pi40 X := by
  rw [piSym2_explicit]
  ext ⟨i₁, i₂⟩ k
  simp only [pi40, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_five, tensorProd_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k
  all_goals simp [J_40, invSqrt2, invSqrt6, sqrt2Div3]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq, sqrt2C_cube, sqrt3C_sq]
  all_goals ring

theorem W_40_intertwine (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (piSym3 X ⊗ₘ X) * W_40 = W_40 * pi40 X := by
  rw [piSym3_explicit]
  ext ⟨i₁, i₂⟩ k
  simp only [pi40, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.sum_univ_two, Fin.sum_univ_five, tensorProd_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k
  all_goals simp [W_40, invSqrt2, sqrt3Div2]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq, sqrt3C_sq]
  all_goals ring

theorem J_31_intertwine (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (piSym2 X ⊗ₘ piSym2 X) * J_31 = J_31 * pi31 X := by
  dsimp [pi31]
  rw [piSym2_explicit]
  ext ⟨i₁, i₂⟩ k
  simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_three, tensorProd_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k
  all_goals simp [J_31, invSqrt2]
  all_goals ring_nf
  all_goals simp only [sqrt2C_cube]
  all_goals ring

theorem W_31_intertwine (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (piSym3 X ⊗ₘ X) * W_31 = W_31 * pi31 X := by
  dsimp [pi31]
  rw [piSym3_explicit, piSym2_explicit]
  ext ⟨i₁, i₂⟩ k
  simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_three,
    tensorProd_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k
  all_goals simp [W_31]
  all_goals dsimp only [invSqrt2, sqrt3Div2]
  all_goals ring_nf
  all_goals simp only [sqrt2C_sq, sqrt3C_sq]
  all_goals ring

/-- Verification that `pi40` and `pi31` coincide with the isometric compressions of both the
source and target representations. -/
theorem pi40_and_pi31_eq_compressions (X : Matrix (Fin 2) (Fin 2) ℂ) :
    J_40ᴴ * (piSym2 X ⊗ₘ piSym2 X) * J_40 = pi40 X ∧
    W_40ᴴ * (piSym3 X ⊗ₘ X) * W_40 = pi40 X ∧
    J_31ᴴ * (piSym2 X ⊗ₘ piSym2 X) * J_31 = pi31 X ∧
    W_31ᴴ * (piSym3 X ⊗ₘ X) * W_31 = pi31 X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, J_40_intertwine, ← Matrix.mul_assoc, J_40_isometry, Matrix.one_mul]
  · rw [Matrix.mul_assoc, W_40_intertwine, ← Matrix.mul_assoc, W_40_isometry, Matrix.one_mul]
  · rw [Matrix.mul_assoc, J_31_intertwine, ← Matrix.mul_assoc, J_31_isometry, Matrix.one_mul]
  · rw [Matrix.mul_assoc, W_31_intertwine, ← Matrix.mul_assoc, W_31_isometry, Matrix.one_mul]

/-! ## 5. Unconditional Instantiation of Pillar II for `GL₂` (`9D → 8D`) and Non-Commuting Witness -/

/-- The two active Schur-Weyl sectors `(4, 0)` (5D) and `(3, 1)` (3D) of `Sym³ ℂ² ⊗ ℂ²`. -/
inductive GL2ActiveSector : Type
  | sec40 : GL2ActiveSector
  | sec31 : GL2ActiveSector
  deriving DecidableEq

instance instFintypeGL2ActiveSector : Fintype GL2ActiveSector where
  elems := {.sec40, .sec31}
  complete x := by cases x <;> simp

/-- Basis index type of each active sector (`Fin 5` for `(4,0)`, `Fin 3` for `(3,1)`). -/
abbrev gl2SectorDim : GL2ActiveSector → Type
  | .sec40 => Fin 5
  | .sec31 => Fin 3

instance instFintypeGL2SectorDim (β : GL2ActiveSector) : Fintype (gl2SectorDim β) := by
  cases β <;> dsimp [gl2SectorDim] <;> infer_instance

instance instDecidableEqGL2SectorDim (β : GL2ActiveSector) : DecidableEq (gl2SectorDim β) := by
  cases β <;> dsimp [gl2SectorDim] <;> infer_instance

/-- Concrete `EquivariantBlockExtractionData` instantiating Pillar II for the `9D → 8D`
extraction `(Sym² ℂ²)^{⊗ 2} → Sym³ ℂ² ⊗ ℂ²` across **all** `X ∈ M₂(ℂ)`. -/
abbrev gl2NineToEightData : EquivariantBlockExtractionData where
  Sample := Matrix (Fin 2) (Fin 2) ℂ
  D_src := Fin 3 × Fin 3
  d_mu := Fin 4
  d_nu := Fin 2
  Sector := GL2ActiveSector
  d_sector := gl2SectorDim
  R X := piSym2 X ⊗ₘ piSym2 X
  pi_mu := piSym3
  pi_nu X := X
  pi_sector
    | .sec40, X => pi40 X
    | .sec31, X => pi31 X
  l_mult _ := 1
  N_mult _ := 1
  hN_pos_of_active _ _ := Nat.zero_lt_one
  J
    | .sec40, _ => J_40
    | .sec31, _ => J_31
  W
    | .sec40, _ => W_40
    | .sec31, _ => W_31
  J_isometry
    | .sec40, _ => J_40_isometry
    | .sec31, _ => J_31_isometry
  J_orth_same _ r₁ r₂ hne := absurd (Subsingleton.elim r₁ r₂) hne
  J_orth_diff
    | .sec40, .sec40, _, _, hne => absurd rfl hne
    | .sec40, .sec31, _, _, _ => J_40_orth_J_31
    | .sec31, .sec40, _, _, _ => J_31_orth_J_40
    | .sec31, .sec31, _, _, hne => absurd rfl hne
  J_intertwine
    | .sec40, _, X => J_40_intertwine X
    | .sec31, _, X => J_31_intertwine X
  W_isometry
    | .sec40, _ => W_40_isometry
    | .sec31, _ => W_31_isometry
  W_orth_same _ a₁ a₂ hne := absurd (Subsingleton.elim a₁ a₂) hne
  W_orth_diff
    | .sec40, .sec40, _, _, hne => absurd rfl hne
    | .sec40, .sec31, _, _, _ => W_40_orth_W_31
    | .sec31, .sec40, _, _, _ => W_31_orth_W_40
    | .sec31, .sec31, _, _, hne => absurd rfl hne
  W_complete := by
    have hsum : (∑ β : GL2ActiveSector, ∑ _a : Fin 1,
        (GL2ActiveSector.rec (motive := fun b => Matrix (Fin 4 × Fin 2) (gl2SectorDim b) ℂ)
          W_40 W_31 β) *
        (GL2ActiveSector.rec (motive := fun b => Matrix (Fin 4 × Fin 2) (gl2SectorDim b) ℂ)
          W_40 W_31 β)ᴴ) = W_40 * W_40ᴴ + W_31 * W_31ᴴ := by
      change (∑ β ∈ ({GL2ActiveSector.sec40, GL2ActiveSector.sec31} : Finset GL2ActiveSector),
          ∑ _a : Fin 1, _) = _
      rw [Finset.sum_pair (by decide)]
      simp
    exact hsum.trans gl2_target_eight_complete
  W_intertwine
    | .sec40, _, X => W_40_intertwine X
    | .sec31, _, X => W_31_intertwine X

/-- The unit-scale (`s = 1`) completely positive `9D → 8D` extraction map `B_{9→8}`
instantiated directly from Pillar II (`2` Kraus operators `W_40 J_40ᴴ` and `W_31 J_31ᴴ`). -/
abbrev gl2NineToEightCP : KrausCPMap (Fin 3 × Fin 3) (Fin 4 × Fin 2) :=
  gl2NineToEightData.blockExtractCP 1

/-- Direct `2`-Kraus representation indexed by `Fin 2` (`K₀ = W_40 * J_40ᴴ`, `K₁ = W_31 * J_31ᴴ`). -/
def gl2TwoKrausCP : KrausCPMap (Fin 3 × Fin 3) (Fin 4 × Fin 2) where
  ι := Fin 2
  instFintype := inferInstance
  kraus
    | 0 => W_40 * J_40ᴴ
    | 1 => W_31 * J_31ᴴ

/-- Canonical `Fin 9` / `Fin 8` reindexed form `M₉(ℂ) → M₈(ℂ)` of `B_{9→8}`. -/
def gl2TwoKrausCP_fin9_fin8 : KrausCPMap (Fin 9) (Fin 8) where
  ι := Fin 2
  instFintype := inferInstance
  kraus
    | 0 => Matrix.reindex finProdFinEquiv finProdFinEquiv (W_40 * J_40ᴴ)
    | 1 => Matrix.reindex finProdFinEquiv finProdFinEquiv (W_31 * J_31ᴴ)

private lemma sum_gl2ActiveSector {M : Type*} [AddCommMonoid M] (f : GL2ActiveSector → M) :
    (∑ β : GL2ActiveSector, f β) = f .sec40 + f .sec31 := by
  change (∑ β ∈ ({GL2ActiveSector.sec40, GL2ActiveSector.sec31} : Finset GL2ActiveSector), f β) = _
  exact Finset.sum_pair (by decide)

lemma gl2NineToEightCP_apply_eq_twoKraus (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    gl2NineToEightCP.apply A = gl2TwoKrausCP.apply A := by
  dsimp [gl2NineToEightCP, gl2TwoKrausCP, EquivariantBlockExtractionData.blockExtractCP,
    KrausCPMap.apply, gl2NineToEightData]
  rw [Fintype.sum_sigma, sum_gl2ActiveSector, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp

lemma gl2NineToEightCP_dual_eq_twoKraus (E : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ) :
    gl2NineToEightCP.dual E = gl2TwoKrausCP.dual E := by
  dsimp [gl2NineToEightCP, gl2TwoKrausCP, EquivariantBlockExtractionData.blockExtractCP,
    KrausCPMap.dual, gl2NineToEightData]
  rw [Fintype.sum_sigma, sum_gl2ActiveSector, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp

/-- **Main `GL₂` (`9D → 8D`) Theorem 1 (Simultaneous Two-Row Output & Exact Dark-Singlet Adjoint Effect)**:
At full unit scale `s = 1`, the `2`-Kraus completely positive map `gl2NineToEightCP` (and
`gl2TwoKrausCP`):
1. Simultaneously maps `piSym2(P) ⊗ piSym2(P) ↦ piSym3(P) ⊗ P` and
   `piSym2(Q) ⊗ piSym2(Q) ↦ piSym3(Q) ⊗ Q` for **every** pair `(P, Q)` of `2 × 2` matrices;
2. Has exact adjoint identity effect `B_{9→8}*(I₈) = I₉ - Psi_22 * Psi_22ᴴ`, satisfying
   `0 ≼ B_{9→8}*(I₈) ≼ I₉`. -/
theorem gl2NineToEight_full_extraction_and_effect (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    gl2NineToEightCP.apply (piSym2 P ⊗ₘ piSym2 P) = piSym3 P ⊗ₘ P ∧
    gl2NineToEightCP.apply (piSym2 Q ⊗ₘ piSym2 Q) = piSym3 Q ⊗ₘ Q ∧
    gl2TwoKrausCP.apply (piSym2 P ⊗ₘ piSym2 P) = piSym3 P ⊗ₘ P ∧
    gl2TwoKrausCP.apply (piSym2 Q ⊗ₘ piSym2 Q) = piSym3 Q ⊗ₘ Q ∧
    gl2NineToEightCP.dual 1 = 1 - Psi_22 * Psi_22ᴴ ∧
    LoewnerLE 0 (gl2NineToEightCP.dual 1) ∧
    LoewnerLE (gl2NineToEightCP.dual 1) 1 := by
  have hpair := gl2NineToEightData.blockExtractCP_simultaneous_pair (s := 1) (by norm_num) P Q
  simp only [Complex.ofReal_one, one_smul] at hpair
  have hP : gl2NineToEightCP.apply (piSym2 P ⊗ₘ piSym2 P) = piSym3 P ⊗ₘ P := hpair.1
  have hQ : gl2NineToEightCP.apply (piSym2 Q ⊗ₘ piSym2 Q) = piSym3 Q ⊗ₘ Q := hpair.2
  have hdom := gl2NineToEightData.blockExtractCP_subunital_bound (s := 1) (η := 1)
    (by norm_num) (by norm_num) (fun _ _ => by simp)
  simp only [Complex.ofReal_one, one_smul] at hdom
  have hdual : gl2NineToEightCP.dual 1 = 1 - Psi_22 * Psi_22ᴴ := by
    let I8 : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℂ := 1
    rw [gl2NineToEightCP_dual_eq_twoKraus]
    dsimp [gl2TwoKrausCP, KrausCPMap.dual]
    rw [Fin.sum_univ_two]
    have h0 : (W_40 * J_40ᴴ)ᴴ * I8 * (W_40 * J_40ᴴ) = J_40 * J_40ᴴ := by
      dsimp only [I8]
      rw [Matrix.mul_one, conjTranspose_mul, conjTranspose_conjTranspose]
      calc (J_40 * W_40ᴴ) * (W_40 * J_40ᴴ)
          = J_40 * (W_40ᴴ * W_40) * J_40ᴴ := by simp only [Matrix.mul_assoc]
        _ = J_40 * J_40ᴴ := by rw [W_40_isometry, Matrix.mul_one]
    have h1 : (W_31 * J_31ᴴ)ᴴ * I8 * (W_31 * J_31ᴴ) = J_31 * J_31ᴴ := by
      dsimp only [I8]
      rw [Matrix.mul_one, conjTranspose_mul, conjTranspose_conjTranspose]
      calc (J_31 * W_31ᴴ) * (W_31 * J_31ᴴ)
          = J_31 * (W_31ᴴ * W_31) * J_31ᴴ := by simp only [Matrix.mul_assoc]
        _ = J_31 * J_31ᴴ := by rw [W_31_isometry, Matrix.mul_one]
    change (W_40 * J_40ᴴ)ᴴ * I8 * (W_40 * J_40ᴴ) + (W_31 * J_31ᴴ)ᴴ * I8 * (W_31 * J_31ᴴ) = _
    rw [h0, h1, ← gl2_source_nine_complete]
    abel
  refine ⟨hP, hQ, ?_, ?_, hdual, hdom.1, hdom.2⟩
  · rw [← gl2NineToEightCP_apply_eq_twoKraus]; exact hP
  · rw [← gl2NineToEightCP_apply_eq_twoKraus]; exact hQ

/-- Explicit strictly positive-definite witness matrix `P₀ = diag(3, 1)`. -/
def P0_witness : Matrix (Fin 2) (Fin 2) ℂ := D2

/-- Explicit strictly positive-definite witness matrix `Q₀ = [[2, 1], [1, 2]]`. -/
def Q0_witness : Matrix (Fin 2) (Fin 2) ℂ := X0

/-- **Main `GL₂` (`9D → 8D`) Theorem 2 (Non-Vacuous Strictly Positive-Definite Non-Commuting Pair)**:
`P₀ = diag(3, 1)` and `Q₀ = [[2, 1], [1, 2]]` are both strictly positive definite (`IsPosDef`),
**strictly non-commuting** (`[P₀, Q₀] ≠ 0`), and simultaneously satisfy exact `9D → 8D`
full-dominance bound CP extraction, dark-singlet effect bound `B*(I₈) = I₉ - Ψ_{(2,2)} Ψ_{(2,2)}ᴴ ≼ I₉`,
and reference-state commutativity preservation `[B*(I₄ ⊗ M), R(Q₀)] = 0` for every cofactor `M`
commuting with `Q₀`. -/
theorem gl2NineToEight_noncommuting_posDef_witness :
    IsPosDef P0_witness ∧
    IsPosDef Q0_witness ∧
    (P0_witness * Q0_witness ≠ Q0_witness * P0_witness) ∧
    gl2NineToEightCP.apply (piSym2 P0_witness ⊗ₘ piSym2 P0_witness) =
      piSym3 P0_witness ⊗ₘ P0_witness ∧
    gl2NineToEightCP.apply (piSym2 Q0_witness ⊗ₘ piSym2 Q0_witness) =
      piSym3 Q0_witness ⊗ₘ Q0_witness ∧
    gl2NineToEightCP.dual 1 = 1 - Psi_22 * Psi_22ᴴ ∧
    LoewnerLE 0 (gl2NineToEightCP.dual 1) ∧
    LoewnerLE (gl2NineToEightCP.dual 1) 1 ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * Q0_witness = Q0_witness * M →
      gl2NineToEightCP.dual ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₘ M) *
        (piSym2 Q0_witness ⊗ₘ piSym2 Q0_witness) =
      (piSym2 Q0_witness ⊗ₘ piSym2 Q0_witness) *
        gl2NineToEightCP.dual ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₘ M)) := by
  have hP0 : IsPosDef P0_witness := D2_isPosDef
  have hQ0 : IsPosDef Q0_witness := X0_isPosDef
  have hnoncomm : P0_witness * Q0_witness ≠ Q0_witness * P0_witness := by
    intro hEq
    have h01 := congr_fun (congr_fun hEq 0) 1
    simp [P0_witness, Q0_witness, D2, X0, diag2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  rcases gl2NineToEight_full_extraction_and_effect P0_witness Q0_witness with
    ⟨hexP, hexQ, _, _, hdual, hloew0, hloew1⟩
  refine ⟨hP0, hQ0, hnoncomm, hexP, hexQ, hdual, hloew0, hloew1, ?_⟩
  intro M hM
  have hRQ_H : (piSym2 Q0_witness ⊗ₘ piSym2 Q0_witness).IsHermitian :=
    isHermitian_tensorProd (piSym2_isHermitian hQ0.1) (piSym2_isHermitian hQ0.1)
  have hMuQ_H : (piSym3 Q0_witness).IsHermitian := piSym3_isHermitian hQ0.1
  exact gl2NineToEightData.pullback_effect_commute_ref 1 hRQ_H hMuQ_H hQ0.1 M hM

end SchurWeylBlock.ConcreteGL2AndGL3

end
