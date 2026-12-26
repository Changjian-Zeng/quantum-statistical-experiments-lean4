import QuantumCommon.Core

/-! Reconstructing the identity from two changes of coordinates. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] [DecidableEq F] {d : ℕ}

omit [Fintype F] [DecidableEq F] in
theorem triangle_columns (x : Fin d → F → ℂ) :
    (Matrix.of x)ᵀ * ((Matrix.of x)ᵀ)ᴴ = ∑ i, vecProj (x i) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.sum_apply, transpose_apply, Matrix.of_apply,
    conjTranspose_apply, vecProj_apply]

theorem triangle_inverse {X Y A B : Matrix F (Fin d) ℂ}
    (hx : X * Xᴴ = 1) (hy : Y * Yᴴ = 1)
    (ha : IsUnit (Xᴴ * A)) (hb : IsUnit (Bᴴ * Y)) :
    A * ((Xᴴ * A)⁻¹ * (Xᴴ * Y) * (Bᴴ * Y)⁻¹) * Bᴴ = 1 := by
  have hl : A * (Xᴴ * A)⁻¹ = X := by
    calc
      _ = (X * (Xᴴ * A)) * (Xᴴ * A)⁻¹ := by
        rw [← Matrix.mul_assoc X, hx, Matrix.one_mul]
      _ = X := by
        rw [Matrix.mul_assoc X, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha),
          Matrix.mul_one]
  have hr : (Bᴴ * Y)⁻¹ * Bᴴ = Yᴴ := by
    calc
      _ = (Bᴴ * Y)⁻¹ * ((Bᴴ * Y) * Yᴴ) := by
        rw [Matrix.mul_assoc Bᴴ, hy, Matrix.mul_one]
      _ = Yᴴ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hb),
          Matrix.one_mul]
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hl, Matrix.mul_assoc _ _ Bᴴ, hr,
    ← Matrix.mul_assoc X, hx, Matrix.one_mul, hy]

theorem triangle_formula (x y a b : Fin d → F → ℂ)
    (hx : ∑ i, vecProj (x i) = 1) (hy : ∑ j, vecProj (y j) = 1)
    (ha : IsUnit (((Matrix.of x)ᵀ)ᴴ * (Matrix.of a)ᵀ))
    (hb : IsUnit (((Matrix.of b)ᵀ)ᴴ * (Matrix.of y)ᵀ)) :
    let X := (Matrix.of x)ᵀ
    let Y := (Matrix.of y)ᵀ
    let A := (Matrix.of a)ᵀ
    let B := (Matrix.of b)ᵀ
    let D := (Xᴴ * A)⁻¹ * (Xᴴ * Y) * (Bᴴ * Y)⁻¹
    A * D * Bᴴ = 1 :=
  triangle_inverse ((triangle_columns x).trans hx) ((triangle_columns y).trans hy) ha hb

end QuantumCommon
