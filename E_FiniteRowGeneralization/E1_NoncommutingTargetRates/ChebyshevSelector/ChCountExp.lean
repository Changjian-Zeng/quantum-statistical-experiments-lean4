import ChChoose

namespace ChebyshevSelector
open Real

variable {m K N : ℕ} {r b x : ℝ}

theorem count_exp (hK : 0 < K) (hm : K ≤ m) (hN : N ≤ 3^K)
    (hb : b ≤ K) (hr : r ≤ 1)
    (hx : |x| ≤ 2 * exp (-19 * K * ScaleLog m K)) :
    N * exp b * |x| ≤ exp (-r * K / 8) := by
  have he₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have he₃ : (3:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
  have hc : (N:ℝ) ≤ exp (K*2) := by
    rw [exp_nat_mul]
    exact (show (N:ℝ) ≤ 3^K by exact_mod_cast hN).trans
      (pow_le_pow_left₀ (by norm_num) he₃ K)
  have hs : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs' := mul_le_mul_of_nonneg_left (scale_log hK hm) (show (0:ℝ) ≤ K by positivity)
  have hr' := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ K by positivity)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hc (exp_pos b).le) hx
    (abs_nonneg _) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he₂ (exp_pos _).le) (by positivity)) ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem count_ratio (hK : 0 < K) (hm : K ≤ m) (hN : N ≤ 3^K)
    (hb : b ≤ K) (hr : r ≤ 1)
    (hx : |x| ≤ 2 * exp (-19 * K * ScaleLog m K)) :
    |(N * exp b / exp (-r * K / 8)) * x| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ N * exp b / exp (-r * K / 8)),
    div_mul_eq_mul_div,div_le_one (exp_pos _)]
  exact count_exp hK hm hN hb hr hx

theorem count_test_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V} (ha : ‖A‖ ≤ exp b) :
    ‖(exp b)⁻¹ • A‖ ≤ 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (exp_pos _)),
    ← div_eq_inv_mul,div_le_one (exp_pos _)]
  exact ha

end ChebyshevSelector
