import QuantumSpectral.PathSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Matrix entries as vectors, and the action of left multiplication. -/
noncomputable section
namespace QuantumSpectral

open Matrix
open scoped Kronecker

variable {d : ℕ}

def flat (X : Space d) : Fin d × Fin d → ℂ := fun i => X i.1 i.2

def unflat (v : Fin d × Fin d → ℂ) : Space d := Matrix.of fun i j => v (i,j)

theorem flat_unflat (v : Fin d × Fin d → ℂ) : flat (unflat v) = v := rfl

theorem unflat_flat (X : Space d) : unflat (flat X) = X := rfl

theorem flat_add (X Y : Space d) : flat (X+Y) = flat X + flat Y := rfl

theorem flat_smul (c : ℂ) (X : Space d) : flat (c • X) = c • flat X := rfl

def flatLinear (d : ℕ) : Space d ≃ₗ[ℂ] (Fin d × Fin d → ℂ) where
  toFun := flat
  invFun := unflat
  left_inv := unflat_flat
  right_inv := flat_unflat
  map_add' := flat_add
  map_smul' := flat_smul

theorem flat_dot (X Y : Space d) : star (flat X) ⬝ᵥ flat Y = (Xᴴ * Y).trace := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [flat, Pi.star_apply, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]

def leftMat (X : Space d) : Mat (Fin d × Fin d) := X ⊗ₖ (1 : Space d)

theorem leftMat_mulVec_flat (X Y : Space d) : leftMat X *ᵥ flat Y = flat (X * Y) := by
  funext ⟨i,j⟩
  simp [leftMat, flat, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.mul_apply, mul_ite, ite_mul]

theorem leftMat_mul (X Y : Space d) : leftMat (X * Y) = leftMat X * leftMat Y := by
  unfold leftMat
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem leftMat_star (X : Space d) : leftMat Xᴴ = (leftMat X)ᴴ := by
  unfold leftMat
  rw [conjTranspose_kronecker, conjTranspose_one]

theorem leftMat_one (d : ℕ) : leftMat (1 : Space d) = 1 := one_kronecker_one

theorem leftMat_add (X Y : Space d) : leftMat (X+Y) = leftMat X + leftMat Y :=
  add_kronecker _ _ _

theorem leftMat_smul (c : ℂ) (X : Space d) : leftMat (c • X) = c • leftMat X :=
  smul_kronecker _ _ _

def leftMatLinear (d : ℕ) : Space d →ₗ[ℂ] Mat (Fin d × Fin d) where
  toFun := leftMat
  map_add' := leftMat_add
  map_smul' := leftMat_smul

end QuantumSpectral
