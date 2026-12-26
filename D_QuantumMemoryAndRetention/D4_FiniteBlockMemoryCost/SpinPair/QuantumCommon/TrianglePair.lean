import QuantumCommon.PairEffect

/-! Pointwise identities for two families of triangular columns. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

variable {F : Type} [Fintype F] {d : ℕ}

private theorem triangle_action (a b y : F → ℂ) :
    vecMulVec a (star b) *ᵥ y = (star b ⬝ᵥ y) • a := by
  rw [Matrix.vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

theorem triangle_pair (x y a b : F → ℂ) (δ : ℝ) (c : ℂ) :
    star x ⬝ᵥ (pairEffect a b δ c *ᵥ y) =
      (δ:ℂ) * (star x ⬝ᵥ a) * (star a ⬝ᵥ y) +
      (δ:ℂ) * (star x ⬝ᵥ b) * (star b ⬝ᵥ y) +
      c * (star x ⬝ᵥ a) * (star b ⬝ᵥ y) +
      star c * (star x ⬝ᵥ b) * (star a ⬝ᵥ y) := by
  simp only [pairEffect, vecProj, Matrix.add_mulVec, Matrix.smul_mulVec,
    triangle_action, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

omit [Fintype F] in
theorem triangle_matrix (a b : Fin d → F → ℂ) (D : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ =
      ∑ i, ∑ j, D i j • vecMulVec (a i) (star (b j)) := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, transpose_apply,
    Matrix.of_apply, conjTranspose_apply, vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem triangle_cross (x y : F → ℂ) (a b : Fin d → F → ℂ)
    (D : Matrix (Fin d) (Fin d) ℂ) :
    star x ⬝ᵥ (((Matrix.of a)ᵀ * D * ((Matrix.of b)ᵀ)ᴴ) *ᵥ y) =
      ∑ i, ∑ j, D i j * (star x ⬝ᵥ a i) * (star (b j) ⬝ᵥ y) := by
  rw [triangle_matrix]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, triangle_action,
    dotProduct_sum, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QuantumCommon
