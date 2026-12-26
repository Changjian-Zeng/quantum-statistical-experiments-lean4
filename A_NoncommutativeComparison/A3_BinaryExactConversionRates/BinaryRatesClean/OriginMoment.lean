import MixedData
import AngleMean
import DefectMean

noncomputable section
namespace SphereCalculus
open Matrix SphereMoments CircleLimits MeasureTheory

set_option maxHeartbeats 1200000

variable {D : Type} [Fintype D]

theorem origin_inner (x y z : D → ℂ) (g : (D → ℂ) → ℝ) (n : ℕ) :
    (∫ w, packTwo x y n g 0 (w,z) ∂directions Unit) =
      2 * ((n : ℝ) + Fintype.card D) * (shiftScore x y z (n+1) * g z) +
      2 * ((2 * ((n : ℝ) + Fintype.card D) + 1) *
        (axisCoord x z ^ (n+1) * axisCoord y z) - axisCoord x z ^ (n+1)) := by
  let _ := directions_prob Unit
  have c : Continuous (fun w => coeffR x y z w ^ 2) :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((continuous_apply ()).mul continuous_const))).pow 2
  have i : Integrable (fun w => coeffR x y z w ^ 2) (directions Unit) :=
    shell_int fun _ _ => c.continuousAt
  simp only [packTwo, profile_origin]
  rw [integral_const_mul, integral_sub (i.const_mul _) (integrable_const _),
    integral_const_mul, angle_mean, integral_const, probReal_univ, one_smul, shiftScore]
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem origin_moment [Nonempty D] [DecidableEq D] {x y : D → ℂ}
    (h : FramePair x y) {g : (D → ℂ) → ℝ} (c : Continuous g) (n : ℕ)
    (i : Integrable (packTwo x y n g 0) (mixMeasure D)) :
    scaleAt D (n+1) * (∫ u, packTwo x y n g 0 u ∂mixMeasure D) =
      2 * ((n : ℝ) + Fintype.card D) * (shiftAt g x y (n+1) + 1) := by
  have j : Integrable (fun z => shiftScore x y z (n+1) * g z) (directions D) := by
    refine shell_int fun z _ => ?_
    unfold shiftScore
    have cx := axis_right_cont x
    have cy := axis_right_cont y
    fun_prop
  have q : Integrable (fun z => axisCoord x z ^ (n+1) * axisCoord y z) (directions D) :=
    shell_int fun _ _ => (((axis_right_cont x).pow _).mul (axis_right_cont y)).continuousAt
  have p := average_int x (n+1)
  let _ := directions_prob Unit
  let _ := directions_prob D
  rw [mixMeasure] at i ⊢
  rw [integral_prod_symm _ i]
  simp_rw [origin_inner]
  rw [integral_add (j.const_mul _) (((q.const_mul _).sub' p).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub (q.const_mul _) p,
    integral_const_mul, ← orthogonal_moment h (n+1), shiftAt, Nat.cast_succ]
  linear_combination 2 * ((n : ℝ) + Fintype.card D) * orthogonal_scaled h (Nat.succ_pos n)

end SphereCalculus

#print axioms SphereCalculus.origin_inner
#print axioms SphereCalculus.origin_moment
