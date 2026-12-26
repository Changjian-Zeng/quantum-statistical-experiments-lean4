import ArcNorm

noncomputable section
namespace AngleArc
open AngleCircle Real MeasureTheory Set
set_option maxHeartbeats 1100000

variable {c s r a : ℝ} {h i j : ℕ}

theorem arc_difference {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (ha : 0 ≤ a) (hp : a ≤ π) (hm : 0 ≤ M)
    (decay : ∀ t : ℝ, a ≤ |t| → |t| ≤ π → |f t| ≤ M) :
    |(2*π)⁻¹ * (∫ t in -π..π, f t) - (2*π)⁻¹ * (∫ t in -a..a, f t)| ≤ M := by
  have L : |∫ t in -π..-a, f t| ≤ M * (π-a) := by
    have g := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -π) (b := -a) (f := f) (C := M) (by
        intro t ht
        rw [uIoc_of_le (neg_le_neg hp)] at ht
        rw [Real.norm_eq_abs]
        have n := abs_of_nonpos (ht.2.trans (neg_nonpos.mpr ha))
        exact decay _ (by linarith [ht.2]) (by linarith [ht.1]))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (neg_le_neg hp))] at g
    linarith
  have R : |∫ t in a..π, f t| ≤ M * (π-a) := by
    have g := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := π) (f := f) (C := M) (by
        intro t ht
        rw [uIoc_of_le hp] at ht
        rw [Real.norm_eq_abs]
        have n := abs_of_nonneg (ha.trans ht.1.le)
        exact decay _ (by rw [n];exact ht.1.le) (by rw [n];exact ht.2))
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp)] at g
  have e : (∫ t in -π..π, f t) - (∫ t in -a..a, f t) =
      (∫ t in -π..-a, f t) + (∫ t in a..π, f t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-π) a)
      (hf.intervalIntegrable a π), ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-π) (-a)) (hf.intervalIntegrable (-a) a)]
    ring
  rw [← mul_sub,e,abs_mul,abs_of_pos (by positivity : 0 < (2*π)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < 2*π)]
  refine (abs_add_le _ _).trans ?_
  nlinarith

theorem arc_tail (u : 0 < c+s*r) (v : 0 < s-c*r)
    (ha : 0 ≤ a) (hp : a ≤ π) (hD : 0 ≤ curve c s r h j) (i : ℕ) :
    |arc c s r h i j π - arc c s r h i j a| ≤
      center c s r h j * exp (-(curve c s r h j * loss a)) := by
  have cont : Continuous (fun t => (orbit c s r h i j t).re) :=
    Complex.continuous_re.comp (continuous_orbit c s r h i j)
  have pos := center_pos u v h j
  apply arc_difference cont ha hp (by positivity)
  intro t l b
  have m : loss a ≤ loss t := by
    have z := Real.cos_le_cos_of_nonneg_of_le_pi ha b l
    rw [Real.cos_abs] at z
    exact sub_le_sub_left z 1
  refine (Complex.abs_re_le_norm _).trans ((circle_norm u v h i j t).trans ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left m hD))) pos.le

theorem full_lower (u : 0 < c+s*r) (v : 0 < s-c*r)
    (ha : 0 ≤ a) (hp : a ≤ π) (hD : 0 ≤ curve c s r h j)
    (pos : center c s r h j * exp (-(curve c s r h j * loss a)) <
      arc c s r h i j a) : 0 < arc c s r h i j π := by
  linarith [(abs_le.mp (arc_tail u v ha hp hD i)).1]

end AngleArc
