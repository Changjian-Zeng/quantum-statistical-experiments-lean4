import UniformAxis
import DefectBound
import DefectMean

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D]

variable {g : (D → ℂ) → ℝ} {x y : D → ℂ} {n : ℕ}

theorem defect_estimate (c : Continuous g) (h : FramePair x y) (hn : 0 < n)
    {ε R : ℝ} (q : 0 ≤ R)
    (k : ∀ z, star z ⬝ᵥ z = 1 → axisCoord x z ^ n * |g z - g x| ≤ axisCoord x z ^ n * ε + R) :
    |momentAt g x y n - shiftAt g x y n| ≤ (Fintype.card D : ℝ) *
      (ε * (Fintype.card D - 1 : ℝ) + scaleAt D n * R) := by
  let _ := directions_prob D
  let F := fun z => axisCoord x z ^ n * (1-axisCoord x z)
  have i : Integrable F (directions D) := shell_int fun _ _ =>
    (((axis_right_cont x).pow n).mul (continuous_const.sub (axis_right_cont x))).continuousAt
  have j := ((i.const_mul ε).add (integrable_const R)).const_mul (Fintype.card D : ℝ)
  rw [centered_defect c h hn, abs_mul, abs_of_nonneg (scale_nonneg D n), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le j ?_) (scale_nonneg D n)).trans_eq ?_
  · exact (directions_unit D).mono fun z u => by
      rw [Real.norm_eq_abs]
      exact defect_bound h u n (k z u) q
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (i.const_mul ε) (integrable_const R),
      integral_const_mul, integral_const,probReal_univ, one_smul]
    have t : scaleAt D n * (∫ z, F z ∂directions D) = (Fintype.card D : ℝ) - 1 :=
      tail_mass h.1 hn
    rw [mul_left_comm, mul_add, mul_left_comm (scaleAt D n) ε, t]

theorem uniform_defect (b : Continuous g) (a : Invariant g) (δ : ℝ) (d : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y, FramePair x y →
      |momentAt g x y n - shiftAt g x y n| ≤ δ := by
  let l := (Fintype.card D : ℝ)
  have lp : 0 < l := Nat.cast_pos.mpr Fintype.card_pos
  let ε := δ / l^2
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨R,t,q⟩ := axis_error b a ε e
  filter_upwards [eventually_gt_atTop 0, t.eventually (Metric.ball_mem_nhds _ e)] with n hn s
  intro x y h
  have j : scaleAt D n * |R n| ≤ ε := by
    rw [← abs_of_nonneg (scale_nonneg D n),← abs_mul]
    simpa [Metric.mem_ball, Real.dist_eq] using (show dist (scaleAt D n * R n) 0 ≤ ε from le_of_lt s)
  refine (defect_estimate b h hn (abs_nonneg (R n)) (ε := ε)
    (fun z u => (q n x h.1 z u).trans (by gcongr; exact le_abs_self _))).trans ?_
  change l * (ε * (l - 1) + _) ≤ δ
  refine (mul_le_mul_of_nonneg_left (add_le_add_right j _) lp.le).trans_eq ?_
  unfold ε
  field_simp
  ring

end SphereCalculus
#print axioms SphereCalculus.defect_estimate
#print axioms SphereCalculus.uniform_defect
