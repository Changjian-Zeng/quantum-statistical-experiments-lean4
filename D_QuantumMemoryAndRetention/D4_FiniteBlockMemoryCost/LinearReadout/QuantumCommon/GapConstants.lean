import QuantumCommon.GapPhase

/-! Numerical bounds for a finite frequency expansion and its tail. -/
namespace QuantumCommon
open Real

variable {k m : ℕ} {L e : ℝ}

private theorem gap_power_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp (n : ℝ) := by
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h n

private theorem gap_exp_six : exp (-6) ≤ 1 / 64 := by
  have h : 64 ≤ exp 6 := by
    have ht := gap_power_exp 6
    norm_num at ht
    exact ht
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

theorem gap_const_one (k m : ℕ) : 1 ≤ (2 : ℝ) ^ ((2*k+4)*m) :=
  one_le_pow₀ (by norm_num)

theorem gap_const_tail (hm : 0 < m) (he : 0 < e) (hl : L ≤ (m : ℝ)) :
    (2 : ℝ) ^ ((2*k+4)*m) *
      (8 * exp 2 * exp (L - e * (8 * ((k : ℝ)+2) * (m : ℝ) / e))) ≤ 1/8 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  rw [mul_div_cancel₀ _ he.ne']
  have ht : (((2*k+4)*m : ℕ) : ℝ) + 2 + (L - 8 * ((k : ℝ)+2) * m) ≤ -6 := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (Nat.cast_nonneg m)]
  calc
    _ ≤ exp (((2*k+4)*m : ℕ) : ℝ) * (8 * exp 2 * exp (L - 8 * ((k : ℝ)+2) * m)) :=
      mul_le_mul_of_nonneg_right (gap_power_exp _) (by positivity)
    _ = 8 * exp ((((2*k+4)*m : ℕ) : ℝ) + 2 + (L - 8 * ((k : ℝ)+2) * m)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ 8 * (1 / 64) := mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr ht).trans gap_exp_six) (by norm_num)
    _ = 1/8 := by norm_num

theorem gap_const_band (hm : 0 < m) {b : ℝ}
    (hb : (4 * (k : ℝ) + 12) * (m : ℝ) ≤ b) :
    (2 : ℝ) ^ ((2*k+4)*m) * ((2*m*k+1 : ℕ) : ℝ) * exp (-b) < 1/4 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have he : ((2*m*k+1 : ℕ) : ℝ) ≤ exp (((2*m*k : ℕ) : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Real.add_one_le_exp _
  have ht : (((2*k+4)*m : ℕ) : ℝ) + ((2*m*k : ℕ) : ℝ) + -b ≤ -6 := by
    push_cast
    nlinarith
  calc
    _ ≤ exp (((2*k+4)*m : ℕ) : ℝ) * exp ((2*m*k : ℕ) : ℝ) * exp (-b) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (gap_power_exp _) he (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = exp ((((2*k+4)*m : ℕ) : ℝ) + ((2*m*k : ℕ) : ℝ) + -b) := by
      rw [Real.exp_add, Real.exp_add]
    _ ≤ 1/64 := (Real.exp_le_exp.mpr ht).trans gap_exp_six
    _ < 1/4 := by norm_num

end QuantumCommon
