import QuantumCommon.Core
import Mathlib.Data.Nat.Choose.Basic

/-! Two square root ratios for adjacent levels of Pascal's triangle. -/
namespace QuantumCommon
open Real

theorem spin_choose_left (n j : ℕ) (hj : j ≤ n) :
    √(n.choose j : ℝ) / √((n+1).choose j : ℝ) =
      √(((n+1-j : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) := by
  rw [← Real.sqrt_div (Nat.cast_nonneg _)]
  congr 1
  have h : 0 < (n+1).choose j := Nat.choose_pos (hj.trans (Nat.le_succ _))
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (Nat.choose_mul_succ_eq n j).trans (Nat.mul_comm _ _)

theorem spin_choose_right (n j : ℕ) (hj : j ≤ n) :
    √(n.choose j : ℝ) / √((n+1).choose (j+1) : ℝ) =
      √(((j+1 : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ)) := by
  rw [← Real.sqrt_div (Nat.cast_nonneg _)]
  congr 1
  have h : 0 < (n+1).choose (j+1) := Nat.choose_pos (Nat.succ_le_succ hj)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast (Nat.mul_comm _ _).trans ((Nat.add_one_mul_choose_eq n j).trans (Nat.mul_comm _ _))

end QuantumCommon
