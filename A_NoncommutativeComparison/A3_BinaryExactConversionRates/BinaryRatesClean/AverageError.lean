import AverageMass

noncomputable section
namespace SphereMoments
open Matrix CircleLimits MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1300000

theorem average_error {D : Type} [Fintype D] [Nonempty D] [DecidableEq D]
    {x : D → ℂ} (u : star x ⬝ᵥ x = 1) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (f : FieldSpace D) {ε R : ℝ}
    (h : ∀ z, star z ⬝ᵥ z = 1 →
      axisCoord x z ^ n * phaseError m f x z ≤ axisCoord x z ^ n * ε + R) :
    ‖avgWord m n f x - f x‖ ≤ ε + sizeAt D n * R := by
  let _ := directions_prob D
  let K (z : D → ℂ) := ((axisCoord x z ^ n : ℝ) : ℂ)
  let F (z : D → ℂ) := (star z ⬝ᵥ x)^m * f z
  have ck : Continuous K := by
    unfold K axisCoord dotProduct
    fun_prop
  have cf : Continuous F := by
    unfold F dotProduct
    fun_prop
  have i : Integrable (fun z => K z * F z) (directions D) :=
    shell_int fun _ _ => (ck.mul cf).continuousAt
  have j : Integrable (fun z => K z * f x) (directions D) :=
    shell_int fun _ _ => (ck.mul continuous_const).continuousAt
  have e : avgWord m n f x - f x =
      (sizeAt D n : ℂ) * ∫ z, K z * F z - K z * f x ∂directions D := by
    rw [integral_sub i j, mul_sub, integral_mul_const, ← mul_assoc]
    unfold K
    rw [integral_complex_ofReal, ← Complex.ofReal_mul, average_mass u hn,
      Complex.ofReal_one, one_mul]
    rfl
  have d : 0 ≤ sizeAt D n := Nat.cast_nonneg _
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg d]
  have a := (average_int x n).mul_const ε
  have b : Integrable (fun _ : D → ℂ => R) (directions D) := integrable_const _
  have bound : (∫ z, ‖K z * F z - K z * f x‖ ∂directions D) ≤
      ∫ z, axisCoord x z ^ n * ε + R ∂directions D := by
    refine integral_mono_ae (i.sub' j).norm (a.add b) ?_
    filter_upwards [directions_unit D] with z hz
    change ‖K z * F z - K z * f x‖ ≤ _
    have pos : 0 ≤ axisCoord x z := sq_nonneg _
    unfold K
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg pos n)]
    exact h z hz
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans bound) d).trans_eq ?_
  rw [integral_add a b, integral_mul_const, integral_const, probReal_univ, one_smul,
    mul_add, ← mul_assoc, average_mass u hn, one_mul]

end SphereMoments

#print axioms SphereMoments.average_error
