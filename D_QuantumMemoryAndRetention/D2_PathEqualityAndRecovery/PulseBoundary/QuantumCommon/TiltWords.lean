import QuantumCommon.WordMoment

/-! A change of measure for the overlap. The tilted likelihood is
bounded by a scalar exponential factor at every word. -/
namespace QuantumCommon
open QCert
variable {I : Type} {p d : I → ℝ}

private theorem word_strictly_positive (hp : ∀ i, 0 < p i) (n : ℕ) (x : IxPow I n) :
    0 < wordWeight p n x := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    change I × IxPow I n at x
    exact mul_pos (hp x.1) (ih x.2)

theorem word_exp_log (hd : ∀ i, 0 < d i) (n : ℕ) (x : IxPow I n) :
    Real.exp (wordSum (fun i => Real.log (d i)) n x) = wordWeight d n x := by
  induction n with
  | zero => exact Real.exp_zero
  | succ n ih =>
    change I × IxPow I n at x
    change Real.exp (Real.log (d x.1) + wordSum (fun i => Real.log (d i)) n x.2) =
      d x.1 * wordWeight d n x.2
    rw [Real.exp_add, Real.exp_log (hd _), ih]

theorem word_tilt_identity (p f : I → ℝ) (s : ℝ) {P : ℝ} (hP : 0 < P)
    (n : ℕ) (x : IxPow I n) :
    P^n * wordWeight (fun i => p i * Real.exp (s*f i) / P) n x =
      wordWeight p n x * Real.exp (s * wordSum f n x) := by
  let r := fun i => p i * Real.exp (s*f i) / P
  induction n with
  | zero =>
    change P^0 * 1 = 1 * Real.exp (s*0)
    simp
  | succ n ih =>
    change I × IxPow I n at x
    change P^(n+1) * (r x.1 * wordWeight r n x.2) =
      (p x.1 * wordWeight p n x.2) * Real.exp (s*(f x.1 + wordSum f n x.2))
    have h₁ : P * r x.1 = p x.1 * Real.exp (s*f x.1) :=
      mul_div_cancel₀ _ hP.ne'
    rw [pow_succ', mul_mul_mul_comm P, h₁, ih, mul_add, Real.exp_add]
    ring

private theorem tilt_scalar {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    Real.exp (s*x) * Real.exp (-|x|) ≤ min 1 (Real.exp x) ∧
    min 1 (Real.exp x) ≤ Real.exp (s*x) := by
  rw [← Real.exp_add]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, min_eq_left (Real.one_le_exp_iff.mpr hx)]
    exact ⟨Real.exp_le_one_iff.mpr (by linarith [mul_le_mul_of_nonneg_right hs.2 hx]),
      Real.one_le_exp_iff.mpr (mul_nonneg hs.1 hx)⟩
  · have hn := le_of_not_ge hx
    rw [abs_of_nonpos hn, min_eq_right (Real.exp_le_one_iff.mpr hn)]
    exact ⟨Real.exp_le_exp.mpr (by linarith [mul_nonpos_of_nonneg_of_nonpos hs.1 hn]),
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonpos_right hs.2 hn])⟩

theorem tilt_bounds [Fintype I] (hp : ∀ i, 0 < p i) (hd : ∀ i, 0 < d i)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hP : 0 < pressure p d s) (n : ℕ) :
    let r := fun i => p i * Real.exp (s * Real.log (d i)) / pressure p d s
    (pressure p d s)^n *
      (∑ x, wordWeight r n x * Real.exp (-|wordSum (fun i => Real.log (d i)) n x|)) ≤
      overlap p d n ∧ overlap p d n ≤ (pressure p d s)^n := by
  let r := fun i => p i * Real.exp (s * Real.log (d i)) / pressure p d s
  let f := fun i => Real.log (d i)
  have hr : ∑ i, r i = 1 := by
    unfold r
    rw [← Finset.sum_div]
    exact div_self hP.ne'
  have w (x : IxPow I n) : (pressure p d s)^n * wordWeight r n x =
      wordWeight p n x * Real.exp (s * wordSum f n x) :=
    word_tilt_identity p f s hP n x
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_assoc, w, mul_assoc, ← word_exp_log hd]
    exact mul_le_mul_of_nonneg_left (tilt_scalar hs (wordSum f n x)).1
      (word_strictly_positive hp n x).le
  · calc
      overlap p d n ≤ (pressure p d s)^n * ∑ x, wordWeight r n x := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        rw [w, ← word_exp_log hd]
        exact mul_le_mul_of_nonneg_left (tilt_scalar hs (wordSum f n x)).2
          (word_strictly_positive hp n x).le
      _ = _ := by rw [word_weight_sum, hr, one_pow, mul_one]

end QuantumCommon

