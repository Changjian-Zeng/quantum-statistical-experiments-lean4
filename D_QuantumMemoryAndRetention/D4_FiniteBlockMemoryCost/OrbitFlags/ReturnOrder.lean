import ReturnMarginal

noncomputable section
namespace LieMemory
open QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

section
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {X : Matrix ι ι ℂ} {J F : Matrix ι τ ℂ}

omit [DecidableEq ι] [DecidableEq τ] in
theorem layer_solution_pd (hx : X.PosSemidef) (hf : X * F = J)
    (hj : ∀ x, J *ᵥ x = 0 → x = 0) : (Jᴴ * F).PosDef := by
  have he : Jᴴ * F = Fᴴ * X * F := by rw [← hf,conjTranspose_mul,hx.isHermitian.eq]
  rw [he]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hx.conjTranspose_mul_mul_same F).isHermitian
  intro x hn
  rw [Matrix.mul_assoc,← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (Matrix.conjTranspose _),
    vecMul_conjTranspose]
  simp only [star_star]
  exact lt_of_le_of_ne (hx.dotProduct_mulVec_nonneg _) fun hz =>
    hn (hj _ (by rw [← hf, ← mulVec_mulVec]; exact hx.dotProduct_mulVec_zero_iff.mp hz.symm))

omit [DecidableEq ι] in
theorem loss_isometry_inj (hj : Jᴴ * J = 1) : ∀ x, J *ᵥ x = 0 → x = 0 := by
  intro x hx
  have hh : Jᴴ *ᵥ (J *ᵥ x) = 0 := by rw [hx,mulVec_zero]
  rwa [mulVec_mulVec,hj,one_mulVec] at hh

end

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

end LieMemory
