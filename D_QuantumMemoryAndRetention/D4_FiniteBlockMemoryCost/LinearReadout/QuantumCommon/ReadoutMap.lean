import QuantumCommon.Core

/-! Matching a pair of unit vectors with a prescribed pair of amplitude columns. -/
namespace QuantumCommon
open Matrix

private theorem readout_diagonal {T : Type} [Fintype T] (X : Matrix T (Fin 2) ℂ)
    (hn : ∀ j, ∑ t, ‖X t j‖ ^ 2 = 1) (j : Fin 2) : (Xᴴ * X) j j = 1 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, hn, Complex.ofReal_one]

private theorem readout_flip {T : Type} [Fintype T] (X : Matrix T (Fin 2) ℂ) :
    (Xᴴ * X) 1 0 = star ((Xᴴ * X) 0 1) := by
  rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem readout_unit (X : Matrix (Fin 2) (Fin 2) ℂ) {c : ℝ}
    (hn : ∀ j, ∑ t, ‖X t j‖ ^ 2 = 1)
    (ho : ∑ t, star (X t 0) * X t 1 = (c:ℂ))
    (hc : 0 ≤ c) (hc' : c ≤ 1/2) : IsUnit X := by
  have h : (Xᴴ * X) 0 1 = (c:ℂ) := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using ho
  have hd : (Xᴴ * X).det ≠ 0 := by
    rw [det_fin_two, readout_diagonal X hn, readout_diagonal X hn, readout_flip, h,
      Complex.star_def, Complex.conj_ofReal, one_mul]
    exact_mod_cast (show 1 - c*c ≠ 0 by nlinarith)
  rw [Matrix.det_mul] at hd
  exact (Matrix.isUnit_iff_isUnit_det X).mpr
    (isUnit_iff_ne_zero.mpr fun he => hd (by rw [he, mul_zero]))

variable {I : Type} [Fintype I]

theorem readout_gram_eq (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (I ⊕ Fin 2) (Fin 2) ℂ)
    (hnX : ∀ j, ∑ t, ‖X t j‖ ^ 2 = 1) (hnY : ∀ j, ∑ t, ‖Y t j‖ ^ 2 = 1)
    (hxy : ∑ t, star (X t 0) * X t 1 = ∑ t, star (Y t 0) * Y t 1) :
    Xᴴ * X = Yᴴ * Y := by
  have h : (Xᴴ * X) 0 1 = (Yᴴ * Y) 0 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using hxy
  ext i j
  fin_cases i <;> fin_cases j
  · exact (readout_diagonal X hnX _).trans (readout_diagonal Y hnY _).symm
  · exact h
  · exact (readout_flip X).trans ((congrArg star h).trans (readout_flip Y).symm)
  · exact (readout_diagonal X hnX _).trans (readout_diagonal Y hnY _).symm

/-- Equality of Gram matrices realizes the prescribed columns by an isometry. -/
theorem readout_map (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (I ⊕ Fin 2) (Fin 2) ℂ)
    (hx : IsUnit X) (h : Xᴴ * X = Yᴴ * Y) :
    ∃ V : Matrix (I ⊕ Fin 2) (Fin 2) ℂ, Vᴴ * V = 1 ∧ V * X = Y := by
  have hi := (Matrix.isUnit_iff_isUnit_det X).mp hx
  have hr := Matrix.mul_nonsing_inv X hi
  have hl : (X⁻¹)ᴴ * Xᴴ = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hr
  refine ⟨Y * X⁻¹, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ Yᴴ Y,
      ← h, ← Matrix.mul_assoc, hl, Matrix.one_mul, hr]
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hi, Matrix.mul_one]

end QuantumCommon
