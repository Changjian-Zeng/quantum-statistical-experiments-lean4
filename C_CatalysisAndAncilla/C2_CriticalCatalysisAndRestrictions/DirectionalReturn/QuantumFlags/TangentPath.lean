import QuantumFlags.LogWindow

/-! A two-point logarithmic tangent inequality obtained by moving all
three arguments along straight segments from one. The derivative of the
weighted remainder is a nonnegative quadratic form along the entire path. -/
noncomputable section
namespace QuantumFlags
open Set

private def segment (u t : ℝ) := 1 + t * (u - 1)

private theorem segment_positive {u t : ℝ} (hu : 0 < u) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < segment u t := by
  unfold segment
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he]
    norm_num
  · linarith [ht.2, mul_pos hp hu]

private theorem segment_derivative (u t : ℝ) :
    HasDerivAt (segment u) (u-1) t := by
  have h := ((hasDerivAt_id' t).mul_const (u-1)).const_add 1
  rw [one_mul] at h
  exact h

private theorem segment_log_derivative {u t : ℝ} (h : 0 < segment u t) :
    HasDerivAt (fun x => Real.log (segment u x)) ((u-1) / segment u t) t := by
  convert (Real.hasDerivAt_log h.ne').comp t (segment_derivative u t) using 1
  · rfl
  ring

private def diagonalGap (z u t : ℝ) :=
  Real.log (segment u t) + (z-u)*t / segment u t - Real.log (segment z t)

private def mixedGap (z u v t : ℝ) :=
  Real.log (segment u t) +
    (z-u) * (Real.log (segment u t) - Real.log (segment v t)) / (u-v) -
    Real.log (segment z t)

private theorem diagonal_derivative {z u t : ℝ}
    (hz : 0 < segment z t) (hu : 0 < segment u t) :
    HasDerivAt (diagonalGap z u) (t / segment z t * ((z-u) / segment u t)^2) t := by
  convert ((segment_log_derivative hu).add (((hasDerivAt_id' t).const_mul (z-u)).div
    (segment_derivative u t) hu.ne')).sub (segment_log_derivative hz) using 1
  · rfl
  field_simp
  unfold segment
  ring

private theorem mixed_derivative {z u v t : ℝ}
    (hz : 0 < segment z t) (hu : 0 < segment u t) (hv : 0 < segment v t) (hne : u ≠ v) :
    HasDerivAt (mixedGap z u v)
      (t / segment z t * ((z-u) / segment u t) * ((z-v) / segment v t)) t := by
  have h : u-v ≠ 0 := sub_ne_zero.mpr hne
  convert ((segment_log_derivative hu).add ((((segment_log_derivative hu).sub
      (segment_log_derivative hv)).const_mul (z-u)).div_const (u-v))).sub
    (segment_log_derivative hz) using 1
  · rfl
  field_simp
  unfold segment
  ring

/-- The off-diagonal term is the divided difference of the logarithm.
The quadratic form need not be strictly positive. -/
theorem tangent_pair (z u v a b d : ℝ)
    (hz : 0 < z) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v)
    (pos : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + d*y^2) :
    (a+2*b+d) * Real.log z ≤
      a * (Real.log u + (z-u)/u) +
      2*b * (Real.log u + (z-u)*(Real.log u-Real.log v)/(u-v)) +
      d * (Real.log v + (z-v)/v) := by
  let f (t : ℝ) := a * diagonalGap z u t + 2*b * mixedGap z u v t + d * diagonalGap z v t
  let g (t : ℝ) := t / segment z t *
    (a * ((z-u) / segment u t)^2 + 2*b * ((z-u) / segment u t) * ((z-v) / segment v t) +
      d * ((z-v) / segment v t)^2)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (g t) t := by
    have zt := segment_positive hz ht
    have ut := segment_positive hu ht
    have vt := segment_positive hv ht
    convert (((diagonal_derivative zt ut).const_mul a).add
      ((mixed_derivative zt ut vt hne).const_mul (2*b))).add
      ((diagonal_derivative zt vt).const_mul d) using 1
    unfold g
    ring
  have mono : MonotoneOn f (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt) (fun t ht =>
      (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have h := interior_subset ht
    rw [(hd t h).deriv]
    exact mul_nonneg (div_nonneg h.1 (segment_positive hz h).le) (pos _ _)
  have bound := mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have endpt (w : ℝ) : segment w 1 = w := by simp [segment]
  have start (w : ℝ) : segment w 0 = 1 := by simp [segment]
  simp only [f, diagonalGap, mixedGap, start, endpt, Real.log_one, mul_zero,
    zero_div, sub_zero, add_zero, mul_one] at bound
  linarith only [bound]

theorem tangent_path (z a b d : ℝ) (hz : 0 < z)
    (pos : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + d*y^2) :
    (a+2*b+d)*Real.log z ≤ a*Real.log 2 + d*(-Real.log 2) +
      (z-2)*(a/2) + (z-1/2)*(2*d) + 2*b*((4*Real.log 2/3)*(z-2)+Real.log 2) := by
  have h := tangent_pair z 2 (1/2) a b d hz (by norm_num) (by norm_num) (by norm_num) pos
  rw [show Real.log (1/2) = -Real.log 2 by rw [one_div, Real.log_inv]] at h
  exact h.trans_eq (by ring)

end QuantumFlags
