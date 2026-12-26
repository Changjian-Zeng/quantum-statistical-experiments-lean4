import QuantumCommon.GapPhase

/-! Simultaneous error bounds for a positive smoothing kernel. -/
namespace QuantumCommon
open Real

private theorem reject_pow (n : ℕ) : (2 : ℝ)^n ≤ exp (n : ℝ) := by
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h n

private theorem reject_exp {M : ℕ} {x : ℝ}
    (h : ((6*M+1 : ℕ) : ℝ) + x ≤ -6) :
    (2 : ℝ)^(6*M+1) * exp x ≤ 1/64 := by
  have he := reject_pow 6
  norm_num at he
  calc
    _ ≤ exp ((6*M+1 : ℕ) : ℝ) * exp x :=
      mul_le_mul_of_nonneg_right (reject_pow _) (Real.exp_pos _).le
    _ ≤ exp (-6) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h
    _ ≤ 1/64 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) he

private theorem reject_smooth {M N p U : ℕ}
    (hM : 0 < M) (hn : 0 < N) (hp : p = 8*M) (hu : U = 2*(p*N)+1) :
    (2 : ℝ)^(6*M+1) * ((U : ℝ)/N * (1/4 : ℝ)^(2*(p-1))) ≤ 1/8 := by
  have hadd (n : ℕ) : (n : ℝ)+1 ≤ (2 : ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr : (U : ℝ)/N ≤ (2 : ℝ)^(16*M) := by
    refine le_trans ?_ (hadd (16*M))
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < N)).mpr
    rw [hu, hp]
    push_cast
    have hn' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    linarith
  have hpow : ((2 : ℝ)^(6*M+1) * 2^(16*M)) * 8 ≤ 4^(2*(p-1)) := by
    rw [show (8 : ℝ) = 2^3 by norm_num, show (4 : ℝ) = 2^2 by norm_num,
      ← pow_add, ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)).mpr
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by positivity)) (by norm_num)).trans hpow

theorem gap_reject {M N p U : ℕ} {L : ℝ}
    (hM : 0 < M) (hn : 0 < N) (hp : p = 8*M) (hu : U = 2*(p*N)+1)
    (hl : L ≤ (M : ℝ)) :
    (2 : ℝ)^(6*M+1) * (4 * exp (-(16*(M : ℝ))) +
      (8*exp 2*exp (L-16*(M : ℝ)) + ((U : ℝ)/N * (1/4 : ℝ)^(2*(p-1))))) < 1/2 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hh := reject_exp (M := M) (x := -(16*(M : ℝ))) (by push_cast; linarith)
  have ht := reject_exp (M := M) (x := 2 + (L-16*(M : ℝ))) (by push_cast; linarith)
  rw [Real.exp_add] at ht
  linarith only [hh, ht, reject_smooth hM hn hp hu]

end QuantumCommon
