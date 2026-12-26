import QuantumCommon.PairedPower

noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {A : Matrix ι ι ℂ} {V F : Matrix ι τ ℂ} {M : Matrix τ τ ℂ}

/-- Shorting in arbitrary full column rank coordinates. The ambient matrix
may be singular and the columns of the embedding need not be orthonormal. -/
theorem shorted_order_iff (hA : A.PosSemidef) (hF : A * F = V)
    (hV : ∀ x, V *ᵥ x = 0 → x = 0) :
    V * M * Vᴴ ≤ A ↔ M ≤ (Vᴴ * F)⁻¹ := by
  let G := (Vᴴ * F)⁻¹
  let R := F * G
  have hp := layer_solution_pd hA hF hV
  have hr : Vᴴ * R = 1 := by
    unfold R
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit)
  have hl : Rᴴ * V = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one] using
      congrArg Matrix.conjTranspose hr
  have ha : A * R = V * G := by rw [show R = F * G from rfl, ← Matrix.mul_assoc, hF]
  constructor
  · intro h
    have ht := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).conjTranspose_mul_mul_same R).nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Rᴴ A, ha, ← Matrix.mul_assoc,
      hl, Matrix.one_mul, ← Matrix.mul_assoc Rᴴ, ← Matrix.mul_assoc Rᴴ, hl,
      Matrix.one_mul, Matrix.mul_assoc, hr, Matrix.mul_one] at ht
    exact sub_nonneg.mp ht
  · intro h
    have ht := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same V).nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul] at ht
    refine (sub_nonneg.mp ht).trans ?_
    let D := 1 - R * Vᴴ
    have hd : Vᴴ * D = 0 := by
      unfold D
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hr, Matrix.one_mul, sub_self]
    have he : A * D = A - V * G * Vᴴ := by
      unfold D
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ha]
    have hz : Rᴴ * A * D = 0 := by
      have hl' : Rᴴ * A = Gᴴ * Vᴴ := by
        simpa only [conjTranspose_mul, hA.isHermitian.eq] using congrArg Matrix.conjTranspose ha
      rw [hl', Matrix.mul_assoc, hd, Matrix.mul_zero]
    have hu := (hA.conjTranspose_mul_mul_same D).nonneg
    have he' : Dᴴ = 1 - V * Rᴴ := by
      simp only [D, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [he', Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc V Rᴴ,
      Matrix.mul_assoc V, hz, Matrix.mul_zero, sub_zero, he] at hu
    exact sub_nonneg.mp hu

/-- The extremal matrix in the chosen coordinates gives a lower bound on the row. -/
theorem shorted_order_le (hA : A.PosSemidef) (hF : A * F = V)
    (hV : ∀ x, V *ᵥ x = 0 → x = 0) :
    V * (Vᴴ * F)⁻¹ * Vᴴ ≤ A :=
  (shorted_order_iff hA hF hV).mpr le_rfl

end QuantumCommon
