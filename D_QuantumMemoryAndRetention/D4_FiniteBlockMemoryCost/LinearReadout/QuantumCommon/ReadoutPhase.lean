import QuantumCommon.ReadoutMap

/-! A phase adjustment preserves the modulus of every linear readout. -/
namespace QuantumCommon
open Matrix

theorem readout_phase (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℂ,
      (∑ t, star (Y t 0) * Y t 1) = (‖∑ t, star (X t 0) * X t 1‖ : ℂ) ∧
      (∀ t j, ‖Y t j‖ = ‖X t j‖) ∧
      ∀ {B : Type} [Fintype B] (V : Matrix B (Fin 2) ℂ) t j, ‖(V * Y) t j‖ = ‖(V * X) t j‖ := by
  let z := ∑ t, star (X t 0) * X t 1
  obtain ⟨w,hw,hz⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ z * w = (‖z‖:ℂ) := by
    by_cases h : z = 0
    · exact ⟨1, norm_one, by simp [h]⟩
    refine ⟨(‖z‖:ℂ)/z, ?_, mul_div_cancel₀ _ h⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]
  let d : Fin 2 → ℂ := ![1,w]
  have hd (j : Fin 2) : ‖d j‖ = 1 := by fin_cases j <;> simp [d,hw]
  let Y := Matrix.of fun i j => X i j * d j
  refine ⟨Y,?_,?_,?_⟩
  · change (∑ t, star (X t 0 * 1) * (X t 1 * w)) = (‖z‖:ℂ)
    simp only [mul_one, ← mul_assoc, ← Finset.sum_mul]
    exact hz
  · intro t j
    simp only [Y, Matrix.of_apply, norm_mul, hd, mul_one]
  · intro B _ V t j
    have he : (V * Y) t j = (V * X) t j * d j := by
      simp only [Matrix.mul_apply, Y, Matrix.of_apply, Finset.sum_mul, mul_assoc]
    rw [he, norm_mul, hd, mul_one]

end QuantumCommon
