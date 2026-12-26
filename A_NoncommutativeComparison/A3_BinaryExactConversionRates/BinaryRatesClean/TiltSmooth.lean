import TiltGram

noncomputable section

namespace SphereMoments

open Matrix WithLp

variable {D : Type} [Fintype D] {x : D → ℂ} {B : (D → ℂ) → ℝ}

theorem axis_mem {z : D → ℂ} (u : star x ⬝ᵥ x = 1) (v : star z ⬝ᵥ z = 1) :
    axisCoord x z ∈ Set.Icc (0 : ℝ) 1 := by
  have c := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 x) (toLp 2 z)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, ← ray_norm, ← ray_norm,
    ofLp_toLp, ofLp_toLp, u, v, Complex.one_re, Real.sqrt_one, mul_one] at c
  exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) c⟩

theorem coord_cont (x : D → ℂ) :
    Continuous (fun a : ℝ × (D → ℂ) => axisCoord x a.2) := by
  unfold axisCoord dotProduct
  fun_prop

theorem axis_height_cont (x : D → ℂ) :
    Continuous (fun a : ℝ × (D → ℂ) => height (axisCoord x a.2) a.1) :=
  (coord_cont x).add (continuous_fst.rexp.mul (continuous_const.sub (coord_cont x)))

theorem axis_num_cont (x : D → ℂ) :
    Continuous (fun a : ℝ × (D → ℂ) =>
      (Fintype.card D : ℝ) * Real.exp a.1 * (1 - axisCoord x a.2)) :=
  (continuous_const.mul continuous_fst.rexp).mul (continuous_const.sub (coord_cont x))

theorem weight_zero_cont (b : Continuous B) (u : star x ⬝ᵥ x = 1)
    (m : ℕ) (t : ℝ) (z : D → ℂ) (v : star z ⬝ᵥ z = 1) (p : 0 < B z) :
    ContinuousAt (Function.uncurry (weightZero B x m)) (t, z) := by
  have pos := height_pos (axis_mem u v) t
  have d : ContinuousAt (fun a : ℝ × (D → ℂ) => B a.2 ^ m) (t, z) :=
    ((b.comp continuous_snd).pow m).continuousAt
  have c : ContinuousAt (fun a : ℝ × (D → ℂ) =>
      height (axisCoord x a.2) a.1 ^ Fintype.card D) (t, z) :=
    ((axis_height_cont x).pow (Fintype.card D)).continuousAt
  exact (c.inv₀ (pow_ne_zero (Fintype.card D) pos.ne')).div d (pow_ne_zero m p.ne')

theorem drift_cont (u : star x ⬝ᵥ x = 1) (t : ℝ) (z : D → ℂ) (v : star z ⬝ᵥ z = 1) :
    ContinuousAt (fun a : ℝ × (D → ℂ) => drift (Fintype.card D) (axisCoord x a.2) a.1)
      (t, z) := by
  exact (axis_num_cont x).continuousAt.div (axis_height_cont x).continuousAt
    (height_pos (axis_mem u v) t).ne'

theorem weight_one_cont (b : Continuous B) (u : star x ⬝ᵥ x = 1)
    (m : ℕ) (t : ℝ) (z : D → ℂ) (v : star z ⬝ᵥ z = 1) (p : 0 < B z) :
    ContinuousAt (Function.uncurry (weightOne B x m)) (t, z) :=
  (drift_cont u t z v).neg.mul (weight_zero_cont b u m t z v p)

theorem weight_two_cont (b : Continuous B) (u : star x ⬝ᵥ x = 1)
    (m : ℕ) (t : ℝ) (z : D → ℂ) (v : star z ⬝ᵥ z = 1) (p : 0 < B z) :
    ContinuousAt (Function.uncurry (weightTwo B x m)) (t, z) := by
  have c : ContinuousAt (fun a : ℝ × (D → ℂ) => bend (Fintype.card D) (axisCoord x a.2) a.1)
      (t, z) :=
    ((axis_num_cont x).mul (coord_cont x)).continuousAt.div
      ((axis_height_cont x).pow 2).continuousAt (pow_ne_zero 2 (height_pos (axis_mem u v) t).ne')
  exact (((drift_cont u t z v).pow 2).sub c).mul (weight_zero_cont b u m t z v p)

theorem weight_zero_deriv (B : (D → ℂ) → ℝ) (u : star x ⬝ᵥ x = 1)
    (m : ℕ) (t : ℝ) (z : D → ℂ) (v : star z ⬝ᵥ z = 1) :
    HasDerivAt (fun s => weightZero B x m s z) (weightOne B x m t z) t := by
  rw [weightOne, weightZero, ← mul_div_assoc]
  exact (tilt_deriv (Fintype.card D) (axis_mem u v) t).div_const _

theorem weight_one_deriv (B : (D → ℂ) → ℝ) (u : star x ⬝ᵥ x = 1)
    (m : ℕ) (t : ℝ) (z : D → ℂ) (v : star z ⬝ᵥ z = 1) :
    HasDerivAt (fun s => weightOne B x m s z) (weightTwo B x m t z) t := by
  simp only [weightOne, weightTwo, weightZero, ← mul_div_assoc]
  exact (tilt_second (Fintype.card D) (axis_mem u v) t).div_const _

end SphereMoments

#print axioms SphereMoments.axis_mem
#print axioms SphereMoments.coord_cont
#print axioms SphereMoments.axis_height_cont
#print axioms SphereMoments.axis_num_cont
#print axioms SphereMoments.weight_zero_cont
#print axioms SphereMoments.drift_cont
#print axioms SphereMoments.weight_one_cont
#print axioms SphereMoments.weight_two_cont
#print axioms SphereMoments.weight_zero_deriv
#print axioms SphereMoments.weight_one_deriv
