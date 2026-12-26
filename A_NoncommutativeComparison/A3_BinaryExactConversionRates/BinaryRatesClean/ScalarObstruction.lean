import StaticDistance

noncomputable section

namespace SphereMoments

open MeasureTheory

set_option maxHeartbeats 1200000

theorem scalar_obstruction_value (c : ℂ) :
    (∫ p : ℝ in 0..1, p * (1 - p) * (p ^ 6 + (1 - p) ^ 6) *
      (‖((2 * (1 - p) : ℝ) : ℂ) - c‖ ^ 2 - 2 * p * (1 - p))) =
        ‖c - 1‖ ^ 2 / 36 + 7 / 1980 := by
  let f (p : ℝ) := p ^ 7 * (1 - p) *
    (‖((2 * (1 - p) : ℝ) : ℂ) - c‖ ^ 2 - 2 * p * (1 - p))
  let g (p : ℝ) := p ^ 7 * (1 - p) *
    (‖((2 * p : ℝ) : ℂ) - c‖ ^ 2 - 2 * p * (1 - p))
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have cr : Continuous (fun p : ℝ => g (1 - p)) := cg.comp (continuous_const.sub continuous_id)
  have ip (n : ℕ) : IntervalIntegrable (fun p : ℝ => p ^ n) volume 0 1 :=
    (continuous_id.pow n).intervalIntegrable _ _
  calc
    _ = ∫ p : ℝ in 0..1, f p + g (1 - p) := by
      apply intervalIntegral.integral_congr
      intro p _
      dsimp only [f, g]
      rw [sub_sub_cancel]
      ring
    _ = ∫ p : ℝ in 0..1, f p + g p := by
      rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cr.intervalIntegrable _ _),
        intervalIntegral.integral_comp_sub_left g, sub_self, sub_zero,
        intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)]
    _ = ∫ p : ℝ in 0..1, 2 * (‖c - 1‖ ^ 2 + 1) * (p ^ 7 - p ^ 8) -
        12 * (p ^ 8 - 2 * p ^ 9 + p ^ 10) := by
      apply intervalIntegral.integral_congr
      intro p _
      simp only [f, g, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im]
      ring
    _ = _ := by
      have j : IntervalIntegrable (fun p : ℝ => 2 * p ^ 9) volume 0 1 :=
        (ip 9).const_mul 2
      have k : IntervalIntegrable (fun p : ℝ => p ^ 8 - 2 * p ^ 9) volume 0 1 :=
        (ip 8).sub j
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (ip 7) (ip 8), intervalIntegral.integral_add k (ip 10),
        intervalIntegral.integral_sub (ip 8) j, intervalIntegral.integral_const_mul]
      norm_num [integral_pow]
      ring

theorem scalar_obstruction (c : ℂ) :
    0 < ∫ p : ℝ in 0..1, p * (1 - p) * (p ^ 6 + (1 - p) ^ 6) *
      (‖((2 * (1 - p) : ℝ) : ℂ) - c‖ ^ 2 - 2 * p * (1 - p)) := by
  rw [scalar_obstruction_value]
  positivity

end SphereMoments

#print axioms SphereMoments.scalar_obstruction_value
#print axioms SphereMoments.scalar_obstruction
