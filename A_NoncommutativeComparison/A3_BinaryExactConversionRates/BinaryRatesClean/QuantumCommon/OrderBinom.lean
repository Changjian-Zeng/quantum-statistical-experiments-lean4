import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform point bound for the simple symmetric walk. -/
namespace QuantumCommon
open Real

theorem even_walk_bound (n : ℕ) :
    (2 * (n:ℝ) + 1) * (Nat.centralBinom n:ℝ)^2 ≤ (4:ℝ)^(2*n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hc : ((n:ℝ)+1) * (Nat.centralBinom (n+1):ℝ) =
        2 * (2 * (n:ℝ)+1) * (Nat.centralBinom n:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    push_cast
    rw [Nat.mul_succ,pow_add]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<((n:ℝ)+1)^2 by positivity)
    calc
      _ = (2*((n:ℝ)+1)+1)*(((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ))^2 := by ring
      _ ≤ ((n:ℝ)+1)^2 * ((2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ)^2 * 4^2) := by
        rw [hc]
        nlinarith only [show 0 ≤ 4 * (2*(n:ℝ)+1) * (Nat.centralBinom n:ℝ)^2 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih (by norm_num))
        (by positivity)

theorem point_walk_sq (m k : ℕ) :
    ((m:ℝ)+1)*(m.choose k:ℝ)^2 ≤ (4:ℝ)^m := by
  rcases Nat.even_or_odd m with ⟨n,rfl⟩|⟨n,rfl⟩
  · rw [← two_mul]
    push_cast
    apply le_trans _ (even_walk_bound n)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.choose_le_centralBinom k n) 2)
      (by positivity)
  · have hm := Nat.choose_le_middle k (2*n+1)
    rw [show (2*n+1)/2 = n by omega] at hm
    have hcc : Nat.centralBinom (n+1) = 2 * (2*n+1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose,Nat.mul_succ,
        Nat.choose_succ_succ',Nat.choose_symm_half,two_mul ((2*n+1).choose n)]
    have h := even_walk_bound (n+1)
    rw [hcc,Nat.mul_succ,pow_succ (4:ℝ) (2*n+1)] at h
    push_cast at h ⊢
    have hm' : ((2*n+1).choose k:ℝ) ≤ ((2*n+1).choose n:ℝ) := by exact_mod_cast hm
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hm' 2) (by positivity))
    nlinarith only [h, sq_nonneg (((2*n+1).choose n:ℝ))]

theorem point_walk_bound (m k : ℕ) :
    √((m:ℝ)+1) * (m.choose k:ℝ) ≤ (2:ℝ)^m := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← pow_mul,Nat.mul_comm m 2,pow_mul]
  norm_num
  exact point_walk_sq m k

end QuantumCommon
