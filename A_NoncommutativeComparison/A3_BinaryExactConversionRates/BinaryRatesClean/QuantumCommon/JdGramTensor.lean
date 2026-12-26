import QuantumCommon.JdGramPower

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

open QCert

variable {D H K : Type}

/-- Rectangular word matrix in the physical input and output coordinates. -/
def jdGramTensor (M : Matrix H D ℂ) (n : ℕ) : Matrix (Fin n → H) (Fin n → D) ℂ :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

theorem jdGram_tensor_mul [Fintype H] (A : Matrix K H ℂ) (B : Matrix H D ℂ) (n : ℕ) :
    jdGramTensor A n * jdGramTensor B n = jdGramTensor (A * B) n := by
  ext x y : 1
  simp only [jdGramTensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t j => A (x t) j * B j (y t))).symm

theorem jdGram_tensor_star (A : Matrix H D ℂ) (n : ℕ) :
    (jdGramTensor A n)ᴴ = jdGramTensor Aᴴ n := by
  ext x y : 1
  simp only [jdGramTensor, Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def, map_prod]

theorem jdGram_tensor_iso [Fintype H] [DecidableEq D] {A : Matrix H D ℂ}
    (ha : Aᴴ * A = 1) (n : ℕ) : (jdGramTensor A n)ᴴ * jdGramTensor A n = 1 := by
  rw [jdGram_tensor_star, jdGram_tensor_mul, ha]
  exact tensorPowerMat_one n

theorem jdGram_tensor_agree [Fintype H] [Fintype K] {P : Type}
    {A : Matrix D H ℂ} {B : Matrix D K ℂ} {J : Matrix H P ℂ} {L : Matrix K P ℂ}
    (he : A * J = B * L) (n : ℕ) :
    jdGramTensor A n * jdGramTensor J n = jdGramTensor B n * jdGramTensor L n := by
  rw [jdGram_tensor_mul, jdGram_tensor_mul, he]

end QuantumCommon
