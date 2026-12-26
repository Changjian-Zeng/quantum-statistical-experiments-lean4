import SumLog

noncomputable section
namespace ExteriorPowers
open Real

theorem powered_error {d : ℕ} [Nonempty (Fin d)] {x y : Fin d → ℝ}
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) {q δ : ℝ} (hq : 0 < q)
    (a b : ∀ k : ℕ, k ≤ d → ℝ) (pa : ∀ k h, 0 < a k h) (pb : ∀ k h, 0 < b k h)
    (ax : ∀ k h, a k h ^ q = initial x k h)
    (by' : ∀ k h, b k h ^ q = initial y k h)
    (he : ∀ k h, |log (a k h) - log (b k h)| ≤ δ) :
    |log (∑ i, x i) - log (∑ i, y i)| ≤ 2 * (q * δ) := by
  apply initial_sum_bound px py
  intro k h
  rw [← ax k h, ← by' k h, log_rpow (pa k h), log_rpow (pb k h),
    ← mul_sub, abs_mul, abs_of_pos hq]
  exact mul_le_mul_of_nonneg_left (he k h) hq.le

end ExteriorPowers
#print axioms ExteriorPowers.powered_error
