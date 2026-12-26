import BlockDiagMemory.Basic

/-! Rectangular tensor powers for support embeddings of finite quantum states. -/
noncomputable section
namespace QuantumErasure
open Matrix BlockDiagMemory

variable {ι α β : Type}

/-- Tensor power of a rectangular matrix using the same word order on both sides. -/
def rectPower (A : Matrix ι α ℂ) (n : ℕ) :
    Matrix (Fin n → ι) (Fin n → α) ℂ :=
  Matrix.of fun x y => ∏ t : Fin n, A (x t) (y t)

theorem rectPower_square (a : Matrix α α ℂ) (n : ℕ) :
    rectPower a n = tensorPowerMat a n := rfl

theorem rectPower_apply (A : Matrix ι α ℂ) (n : ℕ) (x : Fin n → ι) (y : Fin n → α) :
    rectPower A n x y = ∏ t : Fin n, A (x t) (y t) := rfl

theorem rectPower_mul [Fintype α] (A : Matrix ι α ℂ) (B : Matrix α β ℂ) (n : ℕ) :
    rectPower A n * rectPower B n = rectPower (A * B) n := by
  ext x y
  rw [Matrix.mul_apply, rectPower_apply]
  simp only [rectPower_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t j => A (x t) j * B j (y t))).symm

theorem rectPower_star (A : Matrix ι α ℂ) (n : ℕ) :
    (rectPower A n)ᴴ = rectPower Aᴴ n := by
  ext x y
  simp only [Matrix.conjTranspose_apply, rectPower_apply, RCLike.star_def, map_prod]

/-- The power of an isometric embedding still has orthonormal columns. -/
theorem rectPower_iso [Fintype ι] [DecidableEq α] (A : Matrix ι α ℂ)
    (h : Aᴴ * A = 1) (n : ℕ) : (rectPower A n)ᴴ * rectPower A n = 1 := by
  rw [rectPower_star, rectPower_mul, h, rectPower_square, tensorPowerMat_one]

/-- Tensoring a supported state commutes with embedding it in the ambient space. -/
theorem rectPower_state [Fintype α] (A : Matrix ι α ℂ) (a : Matrix α α ℂ) (n : ℕ) :
    rectPower A n * tensorPowerMat a n * (rectPower A n)ᴴ =
      tensorPowerMat (A * a * Aᴴ) n := by
  rw [← rectPower_square, rectPower_star, rectPower_mul, rectPower_mul, rectPower_square]

end QuantumErasure
