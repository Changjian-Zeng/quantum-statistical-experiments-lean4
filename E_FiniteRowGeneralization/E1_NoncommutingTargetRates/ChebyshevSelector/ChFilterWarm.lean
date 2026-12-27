import ChFilterBase

namespace ChebyshevSelector

open Polynomial Polynomial.Chebyshev Real Finset

theorem filter_steps_sq {m a : ℕ} (ha : 0 < a) :
    4 * (m:ℝ) ≤ (FilterSteps m a : ℝ)^2 * a := by
  have h : 0 < (a:ℝ) := by exact_mod_cast ha
  have hu := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (2 * √((m:ℝ)/a))) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hu
  have ht := mul_le_mul_of_nonneg_right hu h.le
  rw [mul_assoc,div_mul_cancel₀ _ h.ne'] at ht
  rw [show (2:ℝ)^2 = 4 by norm_num] at ht
  exact ht

theorem warm_height (j : ℕ) {m a : ℝ} (ha : 0 < a) (hm : a < m)
    (hj : 4*m ≤ (j:ℝ)^2 * a) :
    2 ≤ (T ℝ j).eval ((m+a)/(m-a)) := by
  have h : 0 < m-a := sub_pos.mpr hm
  have hu : 1 ≤ (m+a)/(m-a) := (le_div_iff₀ h).mpr (by linarith)
  refine le_trans ?_ (cheb_growth j hu).1
  rw [div_sub_one h.ne',← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ h]
  linarith only [ha,hm,hj]

theorem warm_argument {m a x : ℝ} (hm : a < m) (hx : x ≤ m) :
    -1 ≤ (m+a)/(m-a) - 2/(m-a)*x ∧
    (a ≤ x → (m+a)/(m-a) - 2/(m-a)*x ≤ 1) := by
  have h : 0 < m-a := sub_pos.mpr hm
  rw [div_mul_eq_mul_div,← sub_div]
  exact ⟨(le_div_iff₀ h).mpr (by linarith),fun h' => (div_le_iff₀ h).mpr (by linarith)⟩

theorem warm_bounded (j : ℕ) {x y : ℝ} (h : 2 ≤ (T ℝ j).eval y)
    (hl : -1 ≤ x) (hu : x ≤ y) : |((T ℝ j).eval y)⁻¹ * (T ℝ j).eval x| ≤ 1 := by
  rw [abs_mul,abs_inv,abs_of_pos (show 0 < (T ℝ j).eval y by linarith),
    inv_mul_le_iff₀ (by linarith), mul_one]
  rcases le_total x 1 with hv | hv
  · exact (cheb_unit j hl hv).trans (by linarith)
  rw [abs_of_nonneg (zero_le_one.trans (cheb_ge_one j hv))]
  exact (cheb_mono j hv hu).1

theorem warm_poly (j : ℕ) {m a : ℝ} (ha : 0 < a) (hm : a < m)
    (hj : 4*m ≤ (j:ℝ)^2 * a) :
    ∃ f : Polynomial ℝ, f.eval 0 = 1 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ m → |f.eval x| ≤ 1) ∧ f.natDegree ≤ j ∧
      (∀ x : ℝ, a ≤ x → x ≤ m → |f.eval x| ≤ 1/2) := by
  let y := (m+a)/(m-a)
  let b := 2/(m-a)
  let d := (T ℝ j).eval y
  have hd : 2 ≤ d := warm_height j ha hm hj
  have hd' : 0 < d := by linarith
  have hb : 0 ≤ b := div_nonneg (by norm_num) (sub_nonneg.mpr hm.le)
  let f := C d⁻¹ * (T ℝ j).comp (C y - C b * X)
  have hval (x : ℝ) : f.eval x = d⁻¹ * (T ℝ j).eval (y-b*x) := by
    simp only [f,eval_mul,eval_C,eval_comp,eval_sub,eval_X]
  refine ⟨f,?_,?_,(natDegree_C_mul_le _ _).trans (cheb_degree j y b),?_⟩
  · rw [hval,mul_zero,sub_zero]
    exact inv_mul_cancel₀ hd'.ne'
  · intro x hx hx'
    rw [hval]
    exact warm_bounded j hd (warm_argument hm hx').1 (sub_le_self y (mul_nonneg hb hx))
  · intro x hx hx'
    rw [hval,abs_mul,abs_inv,abs_of_pos hd',inv_mul_le_iff₀ hd']
    have hu := warm_argument hm hx'
    exact (cheb_unit j hu.1 (hu.2 hx)).trans (by linarith only [hd])

theorem warm_filter {m a : ℕ} (ha : 0 < a) (hm : a < m) :
    ∃ f : Polynomial ℝ, f.eval 0 = 1 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ m → |f.eval x| ≤ 1) ∧ f.natDegree ≤ FilterSteps m a ∧
      (∀ x : ℝ, a ≤ x → x ≤ m → |f.eval x| ≤ 1/2) :=
  warm_poly _ (by exact_mod_cast ha) (by exact_mod_cast hm) (filter_steps_sq ha)

end ChebyshevSelector
