import ChFilterExact

namespace ChebyshevSelector

open Polynomial Polynomial.Chebyshev Real Finset

theorem filter_steps_upper {m u : ℕ} (hu : 0 < u) (hm : u ≤ m) :
    (FilterSteps m u : ℝ) ≤ 3 * √((m:ℝ)/u) := by
  have h : 1 ≤ √((m:ℝ)/u) := Real.one_le_sqrt.mpr
    ((one_le_div (by positivity)).mpr (by exact_mod_cast hm))
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h])

theorem filter_sqrt_step {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    √(m/(x+1)) ≤ 2 * √m * (√(x+1) - √x) := by
  have hh : 1 ≤ 2 * (√(x+1) - √x) * √(x+1) := by
    linarith only [sq_nonneg (√(x+1) - √x),Real.sq_sqrt hx,
      Real.sq_sqrt (show 0 ≤ x+1 by positivity)]
  rw [Real.sqrt_div hm,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg m)]

theorem exact_cost {m K : ℕ} (hm : K ≤ m) :
    ((∑ i ∈ range K, 2 * FilterSteps m (i+1) : ℕ) : ℝ) ≤ 12 * √((m:ℝ)*K) := by
  have hu (i : ℕ) (hi : i ∈ range K) :
      ((2 * FilterSteps m (i+1) : ℕ) : ℝ) ≤
        12 * √(m:ℝ) * (√(↑(i+1) : ℝ) - √(i:ℝ)) := by
    have hc := filter_steps_upper (Nat.succ_pos i) ((mem_range.mp hi).trans_le hm)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [Nat.cast_succ]
    linarith only [filter_sqrt_step (Nat.cast_nonneg i) (Nat.cast_nonneg m)]
  rw [Nat.cast_sum]
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum, sum_range_sub (fun i : ℕ => √(i:ℝ)), Nat.cast_zero,Real.sqrt_zero,
    sub_zero, Real.sqrt_mul (Nat.cast_nonneg m),mul_assoc]

theorem filter_log_ge_one {m K : ℕ} (hK : 0 < K) (hm : K ≤ m) :
    1 ≤ Real.log (Real.exp 1 * m / K) := by
  have hu : Real.exp 1 ≤ Real.exp 1 * m / K :=
    (le_div_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (Real.exp_pos _).le)
  exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos _) hu)

theorem filter_rounds_upper {m K : ℕ} (hK : 0 < K) (hm : K ≤ m) :
    (FilterRounds m K : ℝ) ≤ 101 * (K:ℝ) * Real.log (Real.exp 1 * m / K) := by
  have h := filter_log_ge_one hK hm
  have hg : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hh := one_le_mul_of_one_le_of_one_le hg h
  exact (Nat.ceil_lt_add_one (by linarith only [hh])).le.trans (by linarith only [hh])

theorem filter_sqrt_warm {m K a : ℝ} (hm : 0 ≤ m) (hK : 0 ≤ K) (ha : 0 < a)
    (h : K ≤ 4 * a) :
    K * √(m/a) ≤ 2 * √(m*K) := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hm hK)]

theorem warm_cost {m K : ℕ} (hK : 0 < K) (hm : K ≤ m) :
    ((FilterRounds m K * (2 * FilterSteps m (K-K/3)) : ℕ) : ℝ) ≤
      1212 * √((m:ℝ)*K) * Real.log (Real.exp 1 * m / K) := by
  have ha : 0 < K-K/3 := by omega
  have hl := zero_le_one.trans (filter_log_ge_one hK hm)
  have hs := filter_sqrt_warm (Nat.cast_nonneg m) (Nat.cast_nonneg K)
    (show 0 < ((K-K/3 : ℕ):ℝ) by positivity)
    (by exact_mod_cast (show K ≤ 4 * (K-K/3) by omega))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hu := mul_le_mul (filter_rounds_upper hK hm)
    (mul_le_mul_of_nonneg_left (filter_steps_upper ha (by omega : K-K/3 ≤ m))
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)
  exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right hs hl])

end ChebyshevSelector
