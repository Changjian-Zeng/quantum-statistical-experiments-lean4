import OrthogonalMoment

noncomputable section
namespace SphereCalculus
open CircleLimits SphereMoments MeasureTheory Matrix

variable {D : Type} [Fintype D] [Nonempty D] {x y : D → ℂ} {n : ℕ}

theorem orthogonal_scaled [DecidableEq D] (h : FramePair x y) (hn : 0 < n) :
    scaleAt D n * (∫ z, axisCoord x z ^ n * axisCoord y z ∂directions D) = 1 := by
  rw [scaleAt, size_step, mul_comm _ (sizeAt D n), mul_assoc, orthogonal_moment h,
    average_mass h.1 hn]

omit [Nonempty D] in
theorem axis_right_cont (x : D → ℂ) : Continuous (axisCoord x) :=
  (continuous_const.dotProduct continuous_id).norm.pow 2

theorem defect_zero (h : FramePair x y) (hn : 0 < n) :
    (∫ z, defect x y z n ∂directions D) = 0 := by
  classical
  have e (z : D → ℂ) : defect x y z n =
      axisCoord x z ^ n * (1 - axisCoord x z) -
      ((Fintype.card D : ℝ) - 1) * (axisCoord x z ^ n * axisCoord y z) := by
    rw [defect, mul_sub, mul_left_comm (axisCoord x z ^ n) ((Fintype.card D : ℝ) - 1)]
  have i : Integrable (fun z => axisCoord x z ^ n * (1 - axisCoord x z)) (directions D) := by
    refine shell_int fun z _ => ?_
    have cx := axis_right_cont x
    have cy := axis_right_cont y
    fun_prop
  have j : Integrable (fun z => axisCoord x z ^ n * axisCoord y z) (directions D) := by
    refine shell_int fun z _ => ?_
    have cx := axis_right_cont x
    have cy := axis_right_cont y
    fun_prop
  have q := orthogonal_scaled h hn
  have p : scaleAt D n ≠ 0 := left_ne_zero_of_mul_eq_one q
  have l : scaleAt D n * (∫ z, axisCoord x z ^ n * (1 - axisCoord x z) ∂directions D) =
      (Fintype.card D : ℝ) - 1 := tail_mass h.1 hn
  simp_rw [e]
  rw [integral_sub i (j.const_mul _), integral_const_mul]
  apply mul_left_cancel₀ p
  rw [mul_sub, l, mul_left_comm, q, mul_one, sub_self, mul_zero]

theorem centered_defect [DecidableEq D] {g : (D → ℂ) → ℝ} (c : Continuous g)
    (h : FramePair x y) (hn : 0 < n) :
    momentAt g x y n - shiftAt g x y n =
      scaleAt D n * ∫ z, defect x y z n * (g z - g x) ∂directions D := by
  have i : Integrable (fun z => score x y z n * g z) (directions D) := by
    refine shell_int fun z _ => ?_
    unfold score
    have cx := axis_right_cont x
    have cy := axis_right_cont y
    fun_prop
  have j : Integrable (fun z => shiftScore x y z n * g z) (directions D) := by
    refine shell_int fun z _ => ?_
    unfold shiftScore
    have cx := axis_right_cont x
    have cy := axis_right_cont y
    fun_prop
  have k : Integrable (fun z => defect x y z n) (directions D) := by
    refine shell_int fun z _ => ?_
    unfold defect
    have cx := axis_right_cont x
    have cy := axis_right_cont y
    fun_prop
  have e (z : D → ℂ) : defect x y z n * (g z - g x) =
      (score x y z n * g z - shiftScore x y z n * g z) - defect x y z n * g x := by
    unfold score shiftScore defect
    ring
  simp_rw [e]
  rw [integral_sub (i.sub' j) (k.mul_const _), integral_mul_const, defect_zero h hn,
    zero_mul, sub_zero, integral_sub i j, momentAt, shiftAt, mul_sub]

end SphereCalculus

#print axioms SphereCalculus.orthogonal_scaled
#print axioms SphereCalculus.axis_right_cont
#print axioms SphereCalculus.defect_zero
#print axioms SphereCalculus.centered_defect
