import NewtonData

noncomputable section
namespace SingleSign
open Polynomial

theorem product_scale_coeff {D : Type} [Fintype D] (x : D → ℝ) (q : ℝ) (n : ℕ) :
    (∏ i, (1 + C ((q*x i : ℝ) : ℂ) * X)).coeff n =
      (q : ℂ)^n * (∏ i, (1 + C (x i : ℂ) * X)).coeff n := by
  rw [mul_comm ((q : ℂ)^n), ← comp_C_mul_X_coeff, prod_comp]
  have factor (i : D) : (1 + C (x i : ℂ) * X).comp (C (q : ℂ) * X) =
      1 + C ((q*x i : ℝ) : ℂ) * X := by
    rw [add_comp, one_comp, C_mul_comp, X_comp, ← mul_assoc, ← map_mul,
      Complex.ofReal_mul, mul_comm (x i : ℂ)]
  simp only [factor]

end SingleSign
#print axioms SingleSign.product_scale_coeff
