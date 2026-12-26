import ResidualData

noncomputable section
namespace SphereMoments
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {D : Type} [Fintype D] {B : (D → ℂ) → ℝ}

def mass (B : (D → ℂ) → ℝ) (m : ℕ) (f : C(D → ℂ, ℂ)) : ℝ :=
  ∫ z, ‖f z‖^2 / B z ^ m ∂directions D

theorem mass_int [Nonempty D] (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (f : C(D → ℂ, ℂ)) :
    Integrable (fun z => ‖f z‖^2 / B z ^ m) (directions D) := by
  refine shell_int fun z u => ?_
  exact (f.continuous.norm.pow 2).continuousAt.div (b.pow m).continuousAt
    (pow_ne_zero m (p z u).ne')

theorem mass_nn (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z) (m : ℕ) (f : C(D → ℂ, ℂ)) :
    0 ≤ mass B m f := by
  apply integral_nonneg_of_ae
  exact (directions_unit D).mono fun z u => div_nonneg (sq_nonneg _) (pow_nonneg (p z u).le m)

theorem mass_sub [Nonempty D] (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (m : ℕ) (f g : C(D → ℂ, ℂ)) :
    mass B m (f - g) ≤ 2 * mass B m f + 2 * mass B m g := by
  have i := (mass_int b p m f).const_mul (2 : ℝ)
  have j := (mass_int b p m g).const_mul (2 : ℝ)
  unfold mass
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i j]
  refine integral_mono_ae (mass_int b p m (f - g)) (i.add j) ?_
  filter_upwards [directions_unit D] with z hz
  change ‖f z - g z‖ ^ 2 / B z ^ m ≤ 2 * (‖f z‖ ^ 2 / B z ^ m) + 2 * (‖g z‖ ^ 2 / B z ^ m)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (p z hz).le m)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f z) (g z)) 2).trans
    (by nlinarith [sq_nonneg (‖f z‖ - ‖g z‖)])

theorem mass_smul (B : (D → ℂ) → ℝ) (m : ℕ) (r : ℝ) (f : C(D → ℂ, ℂ)) :
    mass B m (r • f) = r ^ 2 * mass B m f := by
  unfold mass
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change ‖r • f z‖ ^ 2 / B z ^ m = r^2 * (‖f z‖ ^ 2 / B z ^ m)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_div_assoc]

end SphereMoments

#print axioms SphereMoments.mass
#print axioms SphereMoments.mass_int
#print axioms SphereMoments.mass_nn
#print axioms SphereMoments.mass_sub
#print axioms SphereMoments.mass_smul
