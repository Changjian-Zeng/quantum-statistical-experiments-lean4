import QuantumCommon.TiltWords

/-! A centered likelihood comparison including endpoint tilts. When
the minimizer is at an endpoint, centering removes the one-sided drift
without paying an exponential penalty. -/
namespace QuantumCommon
open QCert
variable {I : Type} {p d : I → ℝ}

theorem word_center (f : I → ℝ) (μ : ℝ) (n : ℕ) (x : IxPow I n) :
    wordSum (fun i => f i - μ) n x = wordSum f n x - (n:ℝ)*μ := by
  induction n with
  | zero =>
    change (0:ℝ) = 0 - ((0:ℕ):ℝ)*μ
    simp
  | succ n ih =>
    change I × IxPow I n at x
    change f x.1 - μ + wordSum (fun i => f i - μ) n x.2 =
      f x.1 + wordSum f n x.2 - (((n+1:ℕ):ℝ)*μ)
    rw [ih, Nat.cast_succ]
    ring

theorem edge_scalar {s y : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h₀ : s*y ≤ 0) (h₁ : 0 ≤ (1-s)*y) (x : ℝ) :
    Real.exp (s*x) * Real.exp (-|x-y|) ≤ min 1 (Real.exp x) ∧
    min 1 (Real.exp x) ≤ Real.exp (s*x) := by
  have ha : s*(x-y) ≤ |x-y| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hs.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) hs.2)
  have hb : (1-s)*(-(x-y)) ≤ |x-y| :=
    (mul_le_mul_of_nonneg_left (neg_le_abs _) (sub_nonneg.mpr hs.2)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hs.1))
  rw [← Real.exp_add]
  constructor
  · exact le_min (Real.exp_le_one_iff.mpr (by linarith only [ha,h₀]))
      (Real.exp_le_exp.mpr (by linarith only [hb,h₁]))
  · rcases le_total 0 x with hx | hx
    · exact min_le_of_left_le (Real.one_le_exp_iff.mpr (mul_nonneg hs.1 hx))
    · exact min_le_of_right_le (Real.exp_le_exp.mpr
        (by linarith only [mul_le_mul_of_nonpos_right hs.2 hx]))

private theorem edge_word_nonneg (hp : ∀ i, 0 ≤ p i) (n : ℕ) (x : IxPow I n) :
    0 ≤ wordWeight p n x := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    change I × IxPow I n at x
    exact mul_nonneg (hp x.1) (ih x.2)

theorem edge_tilt_bounds [Fintype I] (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    {s μ : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hP : 0 < pressure p d s)
    (h₀ : s*μ ≤ 0) (h₁ : 0 ≤ (1-s)*μ) (n : ℕ) :
    let r := fun i => p i * Real.exp (s * Real.log (d i)) / pressure p d s
    (pressure p d s)^n *
      (∑ x, wordWeight r n x * Real.exp (-|wordSum (fun i => Real.log (d i)-μ) n x|)) ≤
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
  have h₀' : s*((n:ℝ)*μ) ≤ 0 := by
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h₀
  have h₁' : 0 ≤ (1-s)*((n:ℝ)*μ) := by
    rw [mul_left_comm]
    exact mul_nonneg (Nat.cast_nonneg n) h₁
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_assoc, w, mul_assoc, ← word_exp_log hd, word_center]
    exact mul_le_mul_of_nonneg_left (edge_scalar hs h₀' h₁' (wordSum f n x)).1
      (edge_word_nonneg hp n x)
  · calc
      overlap p d n ≤ (pressure p d s)^n * ∑ x, wordWeight r n x := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        rw [w, ← word_exp_log hd]
        exact mul_le_mul_of_nonneg_left (edge_scalar hs h₀' h₁' (wordSum f n x)).2
          (edge_word_nonneg hp n x)
      _ = _ := by rw [word_weight_sum, hr, one_pow, mul_one]

end QuantumCommon

