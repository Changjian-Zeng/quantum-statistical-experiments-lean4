import QuantumSpectral.Basic
import Mathlib.Data.Matrix.Block

/-! The columns (X,Y) and (Yᴴ,-Xᴴ) are orthogonal when X + Y = 1.
A left inverse for their block matrix is also a right inverse. -/
namespace QuantumSpectral
open Matrix

theorem column_identity {m : ℕ} (X Y M N : Mat (Fin m)) (h : X + Y = 1)
    (hm : M * (Xᴴ * X + Yᴴ * Y) = 1) (hn : N * (Y * Yᴴ + X * Xᴴ) = 1) :
    X * M * Xᴴ + Yᴴ * N * Y = 1 := by
  have comm : Y * X = X * Y := by
    rw [show X = 1 - Y from eq_sub_of_add_eq h, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul]
  have adj : Xᴴ * Yᴴ = Yᴴ * Xᴴ := by
    simpa only [conjTranspose_mul] using congrArg conjTranspose comm
  let C := fromBlocks X Yᴴ Y (-Xᴴ)
  let D := fromBlocks (M * Xᴴ) (M * Yᴴ) (N * Y) (-(N * X))
  have left : D * C = 1 := by
    unfold D C
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc M Yᴴ, ← Matrix.mul_add, hm]
    · rw [mul_neg, Matrix.mul_assoc, Matrix.mul_assoc M Yᴴ, adj, add_neg_cancel]
    · rw [neg_mul, Matrix.mul_assoc, Matrix.mul_assoc N X, comm, add_neg_cancel]
    · rw [neg_mul_neg, Matrix.mul_assoc, Matrix.mul_assoc N X, ← Matrix.mul_add, hn]
  have right : C * D = 1 := mul_eq_one_comm.mp left
  unfold C D at right
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at right
  simpa only [Matrix.mul_assoc] using right.1

end QuantumSpectral
