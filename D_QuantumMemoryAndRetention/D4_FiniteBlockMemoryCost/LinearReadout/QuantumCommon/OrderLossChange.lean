import QuantumCommon.OrderLoss

/-! Shorting under an invertible change of coordinates. -/
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {A : Matrix ι ι ℂ} {V F H : Matrix ι τ ℂ} {S : Matrix τ τ ℂ}

omit [DecidableEq ι] [DecidableEq τ] [Fintype τ] in
/-- All solutions of the row equation give the same Gram matrix. -/
theorem shorted_solution_unique (hA : A.IsHermitian) (hF : A * F = V) (hH : A * H = V) :
    Vᴴ * F = Vᴴ * H := by
  have h : Vᴴ = Fᴴ * A := by rw [← hF, conjTranspose_mul, hA.eq]
  rw [h, Matrix.mul_assoc, Matrix.mul_assoc, hF, hH]

omit [DecidableEq ι] in
/-- The inverse Gram matrix transforms by inverse congruence. The preimage
in the new coordinates may be chosen independently of the old one. -/
theorem shorted_solution_change (hA : A.PosSemidef) (hF : A * F = V)
    (hV : ∀ x, V *ᵥ x = 0 → x = 0) (hS : IsUnit S) (hH : A * H = V * S) :
    ((V * S)ᴴ * H)⁻¹ = S⁻¹ * (Vᴴ * F)⁻¹ * (S⁻¹)ᴴ := by
  have hp := layer_solution_pd hA hF hV
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have ht : Sᴴ * (S⁻¹)ᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using
      congrArg Matrix.conjTranspose (Matrix.nonsing_inv_mul S hu)
  have he : A * (F * S) = V * S := by rw [← Matrix.mul_assoc, hF]
  rw [shorted_solution_unique hA.isHermitian hH he, conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Sᴴ Vᴴ F]
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ S S⁻¹,
    Matrix.mul_nonsing_inv S hu, Matrix.mul_one, Matrix.mul_assoc Sᴴ (Vᴴ * F),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), Matrix.mul_one, ht]

omit [DecidableEq ι] in
/-- The shorted matrix in the ambient space is independent of the chosen frame. -/
theorem shorted_embedding_change (hA : A.PosSemidef) (hF : A * F = V)
    (hV : ∀ x, V *ᵥ x = 0 → x = 0) (hS : IsUnit S) (hH : A * H = V * S) :
    (V * S) * ((V * S)ᴴ * H)⁻¹ * (V * S)ᴴ = V * (Vᴴ * F)⁻¹ * Vᴴ := by
  have hu := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  have ht : (S⁻¹)ᴴ * Sᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg Matrix.conjTranspose hu
  rw [shorted_solution_change hA hF hV hS hH, conjTranspose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc V S, ← Matrix.mul_assoc S S⁻¹, hu, Matrix.one_mul,
    Matrix.mul_assoc _ (S⁻¹)ᴴ, ht, Matrix.mul_one]

end QuantumCommon
