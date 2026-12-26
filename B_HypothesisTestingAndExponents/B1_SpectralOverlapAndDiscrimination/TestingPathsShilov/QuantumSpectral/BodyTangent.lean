import QuantumSpectral.BodyDiagonal
import QuantumSpectral.OneBody

/-! Conjugation of the one-body sum and the positive definite tensor inequality. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m : ℕ}

theorem rotate_le {X Y : Space m} (h : X ≤ Y) (P : Space m) :
    P * X * Pᴴ ≤ P * Y * Pᴴ := by
  rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same _

theorem rotate_body (X U : Space m) (hu : U * Uᴴ = 1) (n : ℕ) :
    matTensorPow U n * body X n * (matTensorPow U n)ᴴ = body (U * X * Uᴴ) n := by
  have unit (k : ℕ) : matTensorPow U k * (matTensorPow U k)ᴴ = 1 := by
    rw [word_adj, ← word_mul,hu,power_unit]
  induction n with
  | zero =>
    change (1 : Space 1) * 0 * (1 : Space 1)ᴴ = 0
    rw [Matrix.mul_zero,Matrix.zero_mul]
  | succ n ih =>
    change (matTensor (matTensorPow U n) U) *
      (matTensor (body X n) (1 : Space m) + matTensor (1 : Space (m^n)) X) *
      (matTensor (matTensorPow U n) U)ᴴ =
      matTensor (body (U * X * Uᴴ) n) (1 : Space m) +
        matTensor (1 : Space (m^n)) (U * X * Uᴴ)
    simp only [matTensor_conjTranspose,Matrix.mul_add,Matrix.add_mul,
      matTensor_mul,Matrix.mul_one,ih,unit,hu]

theorem body_tangent {A : Space m} (ha : A.PosDef) (n : ℕ) :
    ((n:ℝ)+1) • (1 : Space (m^n)) ≤ matTensorPow A n + body A⁻¹ n := by
  let U : Space m := ha.isHermitian.eigenvectorUnitary
  let d := ha.isHermitian.eigenvalues
  let D : Space m := diagonal (fun i => (d i : ℂ))
  let E : Space m := diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))
  have hd : ∀ i, 0 < d i := ha.eigenvalues_pos
  have hu : Uᴴ * U = 1 := ha.isHermitian.eigenvectorUnitary.property.1
  have uh : U * Uᴴ = 1 := ha.isHermitian.eigenvectorUnitary.property.2
  have dec : A = U * D * Uᴴ := ha.isHermitian.spectral_theorem
  have pair : D * E = 1 := by
    unfold D E
    rw [diagonal_mul_diagonal]
    simp only [← Complex.ofReal_mul, mul_inv_cancel₀ (hd _).ne', Complex.ofReal_one,
      diagonal_one]
  have inv : A⁻¹ = U * E * Uᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [dec,← Matrix.mul_assoc _ (U*E) Uᴴ,← Matrix.mul_assoc _ U E,
      Matrix.mul_assoc (U*D) Uᴴ U,hu,Matrix.mul_one,Matrix.mul_assoc U D E,pair,
      Matrix.mul_one,uh]
  have unit : matTensorPow U n * (matTensorPow U n)ᴴ = 1 := by
    rw [word_adj,← word_mul,uh,power_unit]
  have move : matTensorPow U n * matTensorPow D n * (matTensorPow U n)ᴴ =
      matTensorPow A n := by rw [word_adj,← word_mul,← word_mul,← dec]
  have b := rotate_le (body_diagonal d hd n) (matTensorPow U n)
  change matTensorPow U n * (((n:ℝ)+1) • (1 : Space (m^n))) * (matTensorPow U n)ᴴ ≤
    matTensorPow U n * (matTensorPow D n + body E n) * (matTensorPow U n)ᴴ at b
  rwa [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,unit,Matrix.mul_add,
    Matrix.add_mul,move,rotate_body E U uh,← inv] at b

end QuantumSpectral
