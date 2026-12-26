import QuantumCommon.Weight

/-! Every value of a nonnegative finite exponential sum is exposed by a
scalar tilt. Here the slopes are real logs as in `pressure`, so the result
is purely analytic and requires no support assumptions on the arguments. -/
namespace QuantumCommon
open Real

theorem expose_pressure {I : Type} [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (d : I → ℝ) (s : ℝ) :
    ∃ t : ℝ, ∀ r : ℝ, Real.exp (s*t) * pressure p d s ≤ Real.exp (r*t) * pressure p d r := by
  by_cases h : pressure p d s = 0
  · refine ⟨0, fun r => ?_⟩
    rw [h, mul_zero]
    exact mul_nonneg (exp_pos _).le
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (exp_pos _).le))
  let w := fun i => p i * Real.exp (s * Real.log (d i))
  let v := ∑ i, w i * Real.log (d i)
  let t := -v / pressure p d s
  have hz : ∑ i, w i * (t + Real.log (d i)) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    change pressure p d s * (-v / pressure p d s) + v = 0
    field_simp
    ring
  refine ⟨t, fun r => ?_⟩
  calc
    _ = Real.exp (s*t) * (∑ i, w i * ((r-s)*(t + Real.log (d i)) + 1)) := by
      rw [show (∑ i, w i * ((r-s)*(t + Real.log (d i)) + 1)) =
          (r-s) * (∑ i, w i * (t + Real.log (d i))) + ∑ i, w i by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun i _ => by ring),
          hz, mul_zero, zero_add]
      rfl
    _ ≤ _ := by
      unfold pressure
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        _ ≤ Real.exp (s*t) * (w i * Real.exp ((r-s)*(t + Real.log (d i)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
              (mul_nonneg (hp i) (exp_pos _).le)) (exp_pos _).le
        _ = p i * Real.exp (s*t + s * Real.log (d i) + (r-s)*(t + Real.log (d i))) := by
          rw [Real.exp_add, Real.exp_add]
          unfold w
          ring
        _ = _ := by
          rw [show s*t + s * Real.log (d i) + (r-s)*(t + Real.log (d i)) =
              r*t + r * Real.log (d i) by ring, Real.exp_add]
          ring

end QuantumCommon
