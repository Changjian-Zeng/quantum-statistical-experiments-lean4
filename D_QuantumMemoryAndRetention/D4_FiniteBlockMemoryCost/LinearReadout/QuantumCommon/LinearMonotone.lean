import QuantumCommon.LinearCost

/-! Dependence of the extra copy count on the register dimension. -/
namespace QuantumCommon

variable {d e : ℕ} {η : ℝ}

theorem linear_mono (hd : 0 < d) (hde : d ≤ e) (hp : 0 < η) (hs : η < 1) :
    linearCopies d η ≤ linearCopies e η := by
  apply Nat.ceil_mono
  refine div_le_div_of_nonneg_right ?_ (neg_pos.mpr (Real.log_neg hp hs)).le
  exact Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hde) (by norm_num))

theorem linear_le_old (hd : 0 < d) (hp : 0 < η) (hs : η < 1) :
    linearCopies d η ≤ extraCopies d η := by
  apply Nat.ceil_mono
  refine div_le_div_of_nonneg_right ?_ (neg_pos.mpr (Real.log_neg hp hs)).le
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h' : 12424*(d:ℝ) ≤ (2:ℝ)^14 * (d:ℝ)^2 := by
    exact mul_le_mul (by norm_num) (by nlinarith) (by positivity) (by positivity)
  have hh := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (x := (2:ℝ)^14) (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
  push_cast at hh
  exact hh

theorem linear_log_size (F : Type) [Fintype F] (n : ℕ) (η : ℝ) :
    linearCopies ((n+1)^(Fintype.card F ^ 2)) η =
      ⌈(Real.log 12424 + (Fintype.card F : ℝ)^2 * Real.log ((n:ℝ)+1))/(-Real.log η)⌉₊ := by
  unfold linearCopies
  rw [Real.log_mul (by norm_num) (by positivity), Nat.cast_pow, Real.log_pow]
  push_cast
  rfl

end QuantumCommon
