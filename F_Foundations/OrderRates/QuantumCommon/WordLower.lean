import QuantumCommon.WordMoment

/-! A tangent at the negative fluctuation scale gives a lower bound on
the exponential overlap without discarding any exceptional set. -/
namespace QuantumCommon
open QCert
variable {I : Type} [Fintype I]

omit [Fintype I] in
private theorem word_nonneg (r : I → ℝ) (hp : ∀ i, 0 ≤ r i) (n : ℕ) :
    ∀ x, 0 ≤ wordWeight r n x := by
  induction n with
  | zero => exact fun _ => zero_le_one
  | succ n ih =>
    change ∀ x : I × IxPow I n, 0 ≤ r x.1 * wordWeight r n x.2
    exact fun x => mul_nonneg (hp x.1) (ih x.2)

theorem word_abs_upper (r f : I → ℝ) (hr : ∑ i, r i = 1) (hz : ∑ i, r i * f i = 0)
    (hp : ∀ i, 0 ≤ r i) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (ht2 : (n:ℝ)*(∑ i, r i * (f i)^2) ≤ t^2) :
    (∑ x, wordWeight r n x * |wordSum f n x|) ≤ t := by
  have hi (x : IxPow I n) :
      2*t * (wordWeight r n x * |wordSum f n x|) ≤
        wordWeight r n x * (wordSum f n x)^2 + wordWeight r n x * t^2 := by
    have hv := mul_nonneg (word_nonneg r hp n x) (sq_nonneg (|wordSum f n x|-t))
    rw [sub_sq, sq_abs] at hv
    linarith only [hv]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hi x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, word_variance r f hr hz, ← Finset.sum_mul,
    word_weight_sum, hr, one_pow, one_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*t)
  linarith only [h,ht2]

theorem word_exp_abs_lower (r f : I → ℝ) (hr : ∑ i, r i = 1) (hz : ∑ i, r i * f i = 0)
    (hp : ∀ i, 0 ≤ r i) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (ht2 : (n:ℝ)*(∑ i, r i * (f i)^2) ≤ t^2) :
    Real.exp (-t) ≤ ∑ x, wordWeight r n x * Real.exp (-|wordSum f n x|) := by
  have ha := word_abs_upper r f hr hz hp n ht ht2
  calc
    _ ≤ Real.exp (-t) * (∑ x, (wordWeight r n x * (t+1) - wordWeight r n x * |wordSum f n x|)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, word_weight_sum, hr, one_pow, one_mul]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith only [ha])
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - |wordSum f n x|))
        (Real.exp_pos (-t)).le
      rw [← Real.exp_add, show -t + (t - |wordSum f n x|) = -|wordSum f n x| by ring] at h
      apply le_trans _ (mul_le_mul_of_nonneg_left h (word_nonneg r hp n x))
      exact le_of_eq (by ring)

end QuantumCommon
