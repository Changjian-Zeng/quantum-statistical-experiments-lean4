import QuantumCommon.Weight

/-! Word moments by summing the first letter conditionally on the suffix.
The variance identity only uses normalization and centering. -/
namespace QuantumCommon
open QCert
variable {I : Type} [Fintype I]

theorem word_weight_sum (r : I → ℝ) (n : ℕ) :
    (∑ x, wordWeight r n x) = (∑ i, r i)^n := by
  induction n with
  | zero =>
    change (∑ _ : Unit, (1:ℝ)) = _
    simp
  | succ n ih =>
    change (∑ x : I × IxPow I n, r x.1 * wordWeight r n x.2) = _
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']

theorem word_variance (r f : I → ℝ) (hr : ∑ i, r i = 1)
    (hz : ∑ i, r i * f i = 0) (n : ℕ) :
    (∑ x, wordWeight r n x * (wordSum f n x)^2) = (n:ℝ) * ∑ i, r i * (f i)^2 := by
  induction n with
  | zero =>
    change (∑ _ : Unit, (1:ℝ) * (0:ℝ)^2) = _
    simp
  | succ n ih =>
    have aux (w t : ℝ) :
        (∑ i, r i * w * (f i + t)^2) = (∑ i, r i * (f i)^2)*w + w*t^2 := by
      have he (i : I) :
          r i * w * (f i+t)^2 =
            r i * (f i)^2 * w + r i * f i * (2*w*t) + r i * (w*t^2) := by ring
      simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, hr, hz, zero_mul, add_zero,
        one_mul]
    change (∑ x : I × IxPow I n, r x.1 * wordWeight r n x.2 *
      (f x.1 + wordSum f n x.2)^2) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [aux, Finset.sum_add_distrib, ← Finset.mul_sum, word_weight_sum, hr,
      one_pow, ih, Nat.cast_succ]
    ring

end QuantumCommon
