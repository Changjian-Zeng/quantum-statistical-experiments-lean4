import OrbitTensorExponential
import LieMemoryTurns
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

noncomputable section
namespace LieMemory
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d f : ℕ}

def joinBlock (X : Space d) (Y : Space f) : Space (d+f) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)

theorem joinBlock_inj {X X' : Space d} {Y Y' : Space f} :
    joinBlock X Y = joinBlock X' Y' ↔ X = X' ∧ Y = Y' := by
  rw [joinBlock,joinBlock,(Matrix.reindex _ _).injective.eq_iff,Matrix.fromBlocks_inj]
  simp only [true_and]

theorem joinBlock_zero :
    joinBlock (0 : Space d) (0 : Space f) = 0 := by
  rw [joinBlock,fromBlocks_zero]
  rfl

theorem joinBlock_one :
    joinBlock (1 : Space d) (1 : Space f) = 1 := by
  rw [joinBlock,fromBlocks_one]
  exact map_one (Matrix.reindexRingEquiv ℂ finSumFinEquiv)

theorem joinBlock_add (X X' : Space d) (Y Y' : Space f) :
    joinBlock (X+X') (Y+Y') = joinBlock X Y + joinBlock X' Y' := by
  have h := fromBlocks_add X (0 : Matrix (Fin d) (Fin f) ℂ) 0 Y X' 0 0 Y'
  simp only [add_zero] at h
  exact congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) h.symm

theorem joinBlock_neg (X : Space d) (Y : Space f) :
    joinBlock (-X) (-Y) = -joinBlock X Y := by
  have h := fromBlocks_neg X (0 : Matrix (Fin d) (Fin f) ℂ) 0 Y
  simp only [neg_zero] at h
  exact congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) h.symm

theorem joinBlock_sub (X X' : Space d) (Y Y' : Space f) :
    joinBlock (X-X') (Y-Y') = joinBlock X Y - joinBlock X' Y' := by
  rw [sub_eq_add_neg,sub_eq_add_neg,joinBlock_add,joinBlock_neg,sub_eq_add_neg]

theorem joinBlock_smul {𝕜 : Type} [SMulZeroClass 𝕜 ℂ] (r : 𝕜)
    (X : Space d) (Y : Space f) : joinBlock (r • X) (r • Y) = r • joinBlock X Y := by
  have h := fromBlocks_smul r X (0 : Matrix (Fin d) (Fin f) ℂ) 0 Y
  have hz {m n : Type} : r • (0 : Matrix m n ℂ) = 0 := by
    ext
    simp [Matrix.smul_apply]
  rw [hz,hz] at h
  exact congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) h.symm

theorem joinBlock_mul (X X' : Space d) (Y Y' : Space f) :
    joinBlock (X*X') (Y*Y') = joinBlock X Y * joinBlock X' Y' := by
  have h := fromBlocks_multiply X (0 : Matrix (Fin d) (Fin f) ℂ) 0 Y X' 0 0 Y'
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add] at h
  exact (congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) h.symm).trans
    (map_mul (Matrix.reindexRingEquiv ℂ finSumFinEquiv) _ _)

theorem joinBlock_star (X : Space d) (Y : Space f) :
    joinBlock Xᴴ Yᴴ = (joinBlock X Y)ᴴ := by
  have h := fromBlocks_conjTranspose X (0 : Matrix (Fin d) (Fin f) ℂ) 0 Y
  simp only [conjTranspose_zero] at h
  exact congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) h.symm

theorem joinBlock_transpose (X : Space d) (Y : Space f) :
    joinBlock Xᵀ Yᵀ = (joinBlock X Y)ᵀ := by
  have h := fromBlocks_transpose X (0 : Matrix (Fin d) (Fin f) ℂ) 0 Y
  simp only [transpose_zero] at h
  exact congrArg (Matrix.reindex finSumFinEquiv finSumFinEquiv) h.symm

def joinLinear (d f : ℕ) : Space d × Space f →ₗ[ℂ] Space (d+f) where
  toFun A := joinBlock A.1 A.2
  map_add' _ _ := joinBlock_add _ _ _ _
  map_smul' _ _ := joinBlock_smul _ _ _

theorem joinBlock_hermitian {X : Space d} {Y : Space f} :
    (joinBlock X Y).IsHermitian ↔ X.IsHermitian ∧ Y.IsHermitian := by
  rw [IsHermitian, ← joinBlock_star, joinBlock_inj]
  rfl

end LieMemory
