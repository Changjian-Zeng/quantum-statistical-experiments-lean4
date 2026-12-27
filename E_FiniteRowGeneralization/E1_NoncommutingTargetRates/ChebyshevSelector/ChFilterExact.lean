import ChFilterWarm

namespace ChebyshevSelector

open Polynomial Polynomial.Chebyshev Real Finset

theorem exact_cos_bound (x : ℝ) : 1 - Real.cos x ≤ x^2 / 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x/2)) 2
  rw [sq_abs,sq_abs] at h
  have h' := Real.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h'
  linarith only [h,h',Real.sin_sq_add_cos_sq (x/2)]

theorem exact_cos_height {j : ℝ} (hj : 0 < j) :
    j^2 * (1 - Real.cos (π/(2*j))) ≤ 2 := by
  have hh : j^2 * ((π/(2*j))^2 / 2) = π^2 / 8 := by
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left (exact_cos_bound _) (sq_nonneg j)).trans ?_
  rw [hh]
  nlinarith only [Real.pi_lt_four,Real.pi_pos]

theorem exact_angle {m u j : ℝ} (hu : 0 < u) (hm : u ≤ m) (hj : 0 < j)
    (hs : 4*m ≤ j^2 * u) :
    (1-Real.cos (π/(2*j)))/u * m ≤ 2 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hu]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hj)
  linarith only [mul_le_mul_of_nonneg_right (exact_cos_height hj) (hu.trans_le hm).le,hs,hu,hm]

theorem exact_poly (j : ℕ) {m u : ℝ} (hu : 0 < u) (hm : u ≤ m)
    (hs : 4*m ≤ (j:ℝ)^2 * u) :
    ∃ f : Polynomial ℝ, f.eval 0 = 1 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ m → |f.eval x| ≤ 1) ∧ f.natDegree ≤ j ∧ f.eval (u:ℝ) = 0 := by
  have hj : 0 < (j:ℝ) := by
    by_contra! hj
    have he := le_antisymm hj (Nat.cast_nonneg j)
    rw [he] at hs
    linarith only [hu,hm,hs]
  let a := π/(2*(j:ℝ))
  let b := (1-Real.cos a)/u
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hu.le
  have ht : b * m ≤ 2 := exact_angle hu hm hj hs
  let f := (T ℝ j).comp (C 1 - C b * X)
  have hval (x : ℝ) : f.eval x = (T ℝ j).eval (1-b*x) := by
    simp only [f,eval_mul,eval_C,eval_comp,eval_sub,eval_X]
  refine ⟨f,?_,?_,cheb_degree j 1 b,?_⟩
  · rw [hval,mul_zero,sub_zero,T_eval_one]
  · intro x hx hx'
    rw [hval]
    exact cheb_unit j (by linarith only [ht,mul_le_mul_of_nonneg_left hx' hb])
      (sub_le_self 1 (mul_nonneg hb hx))
  · have he : (↑(j:ℤ) : ℝ) * a = π/2 := by
      rw [Int.cast_natCast]
      unfold a
      field_simp
    rw [hval,show b * u = 1 - Real.cos a from div_mul_cancel₀ _ hu.ne',
      sub_sub_cancel,T_real_cos,he,Real.cos_pi_div_two]

theorem exact_filter {m u : ℕ} (hu : 0 < u) (hm : u ≤ m) :
    ∃ f : Polynomial ℝ, f.eval 0 = 1 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ m → |f.eval x| ≤ 1) ∧ f.natDegree ≤ FilterSteps m u ∧
      f.eval (u:ℝ) = 0 :=
  exact_poly _ (by exact_mod_cast hu) (by exact_mod_cast hm) (filter_steps_sq hu)

end ChebyshevSelector
