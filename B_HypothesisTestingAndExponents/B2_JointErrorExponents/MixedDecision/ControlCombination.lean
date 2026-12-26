import FoldedIntersection
noncomputable section
namespace MultipleDecisions
open Matrix BlockDiagMemory Real Filter
open scoped MatrixOrder ComplexOrder

theorem control_deviation (L : ℝ) (k : ℕ) {g : ℝ} (h : 0 < g) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ,
      q^4 ≤ L * ((n:ℝ)+1)^k * exp (-g*n) → q ≤ exp (-(g/8)*n) := by
  filter_upwards [absorb_power L k (show g/2 < g by linarith)] with n hn q hq
  by_contra! hh
  have he := pow_lt_pow_left₀ hh (exp_pos _).le (by decide : (4:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ) * (-(g/8) * n) = -(g/2)*n by push_cast; ring] at he
  exact he.not_ge (hq.trans hn)

theorem control_combination (L B : ℝ) (k : ℕ) (C a : ℝ) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (ha : 16*a ≤ g) (hb : 0 ≤ B) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, ∀ q H : ℝ, 0 ≤ q →
      q^4 ≤ L * ((n:ℝ)+1)^k * exp (-g*n) →
      H ≤ L * ((n:ℝ)+1)^k * exp (-C*n) →
      17*q*H + (1+16*q)*B*exp (-(C-a)*n)*q^2/2 + exp (-(C+h)*n) ≤ exp (-(C+r)*n) := by
  let u := min (g/8) h
  have hu : 0 < u := lt_min (by positivity) hh
  have ug : u ≤ g/8 := min_le_left _ _
  have uh : u ≤ h := min_le_right _ _
  refine ⟨u/2,by positivity,?_⟩
  filter_upwards [control_deviation L k hg,
    absorb_power (3*17*L) k (show C+u/2 < C+g/8 by linarith),
    absorb_power (3*17*B) 0 (show C+u/2 < C-a+g/4 by linarith),
    absorb_power 3 0 (show C+u/2 < C+h by linarith)] with n dq h1 h2 h3 q H hq q4 hv
  have qe := dq q q4
  have qo := qe.trans (Real.exp_le_one_iff.mpr (show -(g/8)*(n:ℝ) ≤ 0 by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))
  have e1 : 3*(17*q*H) ≤ exp (-(C+u/2)*n) := by
    refine le_trans ?_ h1
    rw [show -(C+g/8)*(n:ℝ) = -(g/8)*(n:ℝ) + -C*n by ring,exp_add]
    have v := mul_le_mul_of_nonneg_left hv (show 0 ≤ 3*17*q by positivity)
    have h0 : 0 ≤ L * ((n:ℝ)+1)^k := nonneg_of_mul_nonneg_left
      (le_trans (pow_nonneg hq 4) q4) (exp_pos _)
    have w := mul_le_mul_of_nonneg_right qe (mul_nonneg h0 (exp_pos (-C*n)).le)
    linarith only [v,w]
  have e2 : 3*((1+16*q)*B*exp (-(C-a)*n)*q^2/2) ≤ exp (-(C+u/2)*n) := by
    refine le_trans ?_ h2
    rw [pow_zero,mul_one,show -(C-a+g/4)*(n:ℝ) = -(C-a)*n + ↑(2:ℕ)*(-(g/8)*n) by
      push_cast; ring,exp_add,Real.exp_nat_mul]
    have m := mul_le_mul (show (1+16*q)/2 ≤ 17 by linarith)
      (pow_le_pow_left₀ hq qe 2) (sq_nonneg q) (by norm_num : (0:ℝ) ≤ 17)
    have p := mul_le_mul_of_nonneg_left m (show 0 ≤ B * exp (-(C-a)*n) by positivity)
    linarith only [p]
  simp only [pow_zero,mul_one] at h3
  linarith only [e1,e2,h3]

end MultipleDecisions
