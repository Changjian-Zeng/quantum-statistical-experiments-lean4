import RayBase

namespace RayForms
open Matrix
set_option maxHeartbeats 750000

variable {E : Type} [Fintype E]

theorem dot_cauchy (y z : E → ℂ) :
    ‖star y ⬝ᵥ z‖^2 ≤ (∑ i, ‖y i‖^2) * ∑ i, ‖z i‖^2 := by
  have h : ‖star y ⬝ᵥ z‖ ≤ ∑ i, ‖y i‖ * ‖z i‖ := by
    rw [dotProduct]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul,Pi.star_apply,norm_star])
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖y i‖) (fun i => ‖z i‖))

theorem word_square (y : E → ℂ) (hy : star y ⬝ᵥ y = 1) (n : ℕ) :
    (∑ w : Fin n → E, ‖∏ i, y (w i)‖^2) = 1 := by
  have unit : (∑ i, ‖y i‖^2) = 1 := by
    rw [dotProduct_comm,dotProduct] at hy
    simpa only [Complex.re_sum,Pi.star_apply,Complex.star_def,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq,Complex.one_re] using congrArg Complex.re hy
  simp only [norm_prod,← Finset.prod_pow]
  rw [← Fintype.sum_pow (fun i => ‖y i‖^2),unit,one_pow]

theorem word_cauchy (y : E → ℂ) (hy : star y ⬝ᵥ y = 1) (n : ℕ) (z : (Fin n → E) → ℂ) :
    ‖star (fun w : Fin n → E => ∏ i, y (w i)) ⬝ᵥ z‖^2 ≤ ∑ i, ‖z i‖^2 := by
  simpa only [word_square y hy n,one_mul] using
    dot_cauchy (fun w : Fin n → E => ∏ i, y (w i)) z

end RayForms
#print axioms RayForms.dot_cauchy
#print axioms RayForms.word_square
#print axioms RayForms.word_cauchy
