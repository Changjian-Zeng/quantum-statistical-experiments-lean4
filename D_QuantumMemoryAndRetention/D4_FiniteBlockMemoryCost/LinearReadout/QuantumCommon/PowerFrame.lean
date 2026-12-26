import QuantumCommon.LoopWords

/-! Rectangular tensor powers of the four frames and their two involutions. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

def framePower {ι τ : Type} (A : Matrix ι τ ℂ) (n : ℕ) :
    Matrix (Fin n → ι) (Fin n → τ) ℂ :=
  Matrix.of fun x y => ∏ t : Fin n, A (x t) (y t)

theorem framePower_pair {ι τ : Type} [Fintype τ]
    (A : Matrix ι τ ℂ) (B : Matrix τ ι ℂ) (n : ℕ) :
    framePower A n * framePower B n = tensorPowerMat (A * B) n := by
  ext x y
  simp only [Matrix.mul_apply, tensorPowerMat_apply, framePower, Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t j => A (x t) j * B j (y t))).symm

theorem framePower_star {ι τ : Type} (A : Matrix ι τ ℂ) (n : ℕ) :
    (framePower A n)ᴴ = framePower Aᴴ n := by
  ext x y
  simp only [Matrix.conjTranspose_apply, framePower, Matrix.of_apply, RCLike.star_def, map_prod]

theorem framePower_scalar {ι : Type} (c : ℂ) (A : Matrix ι ι ℂ) (n : ℕ) :
    tensorPowerMat (c • A) n = (c ^ n) • tensorPowerMat A n := by
  ext x y
  simp only [tensorPowerMat_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def powerFrame (n : ℕ) (i : Fin 4) : Matrix (Fin n → Fin 12) (Fin n → Fin 2) ℂ :=
  framePower (loopV i) n

theorem powerFrame_gram (n : ℕ) (i j : Fin 4) :
    (powerFrame n i)ᴴ * powerFrame n j =
      if i = j then ((3:ℂ)^n) • 1 else tensorPowerMat (loopU i j) n := by
  rw [powerFrame, powerFrame, framePower_star, framePower_pair, loop_gram]
  split
  · rw [framePower_scalar, tensorPowerMat_one]
  · rfl

theorem powerFrame_row (n : ℕ) (i : Fin 4) :
    tensorPowerMat (loopX i) n = ((6:ℂ)⁻¹ ^ n) • (powerFrame n i * (powerFrame n i)ᴴ) := by
  rw [loopX, framePower_scalar, powerFrame, framePower_star, framePower_pair]

theorem powerFlip_star (n : ℕ) :
    (tensorPowerMat loopFlip n)ᴴ = tensorPowerMat loopFlip n := by
  rw [tensorPowerMat_conjTranspose, loopFlip_star]

theorem powerSign_star (n : ℕ) :
    (tensorPowerMat loopSign n)ᴴ = tensorPowerMat loopSign n := by
  rw [tensorPowerMat_conjTranspose, loopSign_star]

theorem powerFlip_square (n : ℕ) :
    tensorPowerMat loopFlip n * tensorPowerMat loopFlip n = 1 := by
  rw [tensorPowerMat_mul, loopFlip_square, tensorPowerMat_one]

theorem powerSign_square (n : ℕ) :
    tensorPowerMat loopSign n * tensorPowerMat loopSign n = 1 := by
  rw [tensorPowerMat_mul, loopSign_square, tensorPowerMat_one]

theorem power_flip_sign (n : ℕ) :
    tensorPowerMat loopFlip n * tensorPowerMat loopSign n =
      ((-1:ℂ)^n) • (tensorPowerMat loopSign n * tensorPowerMat loopFlip n) := by
  have he : loopFlip * loopSign = (-1:ℂ) • (loopSign * loopFlip) := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      norm_num [loopFlip, loopSign, Matrix.mul_apply, Fin.sum_univ_two]
  rw [tensorPowerMat_mul, tensorPowerMat_mul, he, framePower_scalar]

theorem power_flip_sign_even {n : ℕ} (hn : Even n) :
    tensorPowerMat loopFlip n * tensorPowerMat loopSign n =
      tensorPowerMat loopSign n * tensorPowerMat loopFlip n := by
  rw [power_flip_sign, hn.neg_one_pow, one_smul]

theorem power_flip_sign_odd {n : ℕ} (hn : Odd n) :
    tensorPowerMat loopFlip n * tensorPowerMat loopSign n =
      -(tensorPowerMat loopSign n * tensorPowerMat loopFlip n) := by
  rw [power_flip_sign, hn.neg_one_pow, neg_one_smul]

end QuantumCommon
