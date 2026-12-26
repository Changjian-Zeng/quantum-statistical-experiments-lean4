import QuantumCommon.SpinAction

/-! Column phases for pairs of two-dimensional orthonormal bases. -/
namespace QuantumCommon
open Matrix

private theorem spin_phase_entry (x : ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ a * (‖x‖ : ℂ) = x := by
  by_cases hx : x = 0
  · exact ⟨1, norm_one, by simp [hx]⟩
  have hn := (norm_pos_iff.mpr hx).ne'
  refine ⟨x / (‖x‖ : ℂ), ?_, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self hn]

theorem spin_bits_unit {c s : ℝ} (h : c^2+s^2=1) :
    (spinBits c s)ᴴ * spinBits c s = 1 := by
  have hc : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, spinBits, spinBit] <;> first | ring1 | linear_combination hc

theorem spin_phase (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : Aᴴ * A = 1) :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℂ) (c s : ℝ),
      Dᴴ * D = 1 ∧ 0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧
      (∀ p : ℝ, D * spinDiag p 1 = spinDiag p 1 * D) ∧
      ∀ i, (D * spinBits c s) i 0 = A i 0 := by
  choose a hu hx using fun i => spin_phase_entry (A i 0)
  refine ⟨diagonal a, ‖A 0 0‖, ‖A 1 0‖, ?_, norm_nonneg _, norm_nonneg _, ?_, ?_, ?_⟩
  · ext i j
    rw [mul_diagonal, Matrix.conjTranspose_apply]
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq, mul_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one, Matrix.one_apply_eq]
    · simp [Ne.symm h, h]
  · have he := congrArg (fun M => M 0 0) ha
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at he
    rw [mul_comm, mul_comm (star (A 1 0)), Complex.star_def,
      Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_add] at he
    exact_mod_cast he
  · intro p
    rw [spinDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  · intro i
    rw [diagonal_mul]
    fin_cases i <;> simpa [spinBits, spinBit] using hx _

end QuantumCommon

