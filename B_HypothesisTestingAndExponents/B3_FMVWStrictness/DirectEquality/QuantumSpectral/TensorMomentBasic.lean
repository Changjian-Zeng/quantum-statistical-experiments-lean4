import QuantumSpectral.Splitting

/-! Tensor powers and positive matrix conventions. -/
namespace QuantumSpectral
open ZeroInterDuality Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {A : Space m}

theorem moment_isPSD (ha : A.PosSemidef) : IsPSD A := by
  obtain ⟨W,hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  rw [hw,Matrix.star_eq_conjTranspose]
  exact isPSD_conjTranspose_mul W

theorem moment_power_id (m : ℕ) (p : ℝ) : matPosRpow (1 : Space m) p = 1 := by
  have h : (1 : Space m)ᴴ * 1 = 1 := by simp
  have h' : (1 : Space m) * (1 : Space m)ᴴ = 1 := by simp
  rw [matPosRpow_eq_of_unitary_diag (isPSD_one m).1 h h' (fun _ => 1) (by simp) p]
  simp

theorem moment_power_tensor (ha : A.PosSemidef) (p : ℝ) (n : ℕ) :
    matPosRpow (matTensorPow A n) p = matTensorPow (matPosRpow A p) n := by
  induction n with
  | zero => exact moment_power_id 1 p
  | succ n ih =>
    change matPosRpow (matTensor (matTensorPow A n) A) p =
      matTensor (matTensorPow (matPosRpow A p) n) (matPosRpow A p)
    rw [matPosRpow_matTensor (moment_isPSD (tensor_positive ha n)) (moment_isPSD ha),ih]

end QuantumSpectral

#print axioms QuantumSpectral.moment_isPSD
#print axioms QuantumSpectral.moment_power_id
#print axioms QuantumSpectral.moment_power_tensor
