import Mathlib

namespace FixedCatalystBridge

variable {x y : ℝ} {p q n m : ℕ}

theorem ratio_bound (hx : 0 < x) (hxy : p*y = q*x) (h : m*y ≤ n*x) :
    q*m ≤ p*n := by
  have h' : (q:ℝ)*m*x ≤ (p:ℝ)*n*x := by
    calc
      (q:ℝ)*m*x = m*(q*x) := by ring
      _ = p*(m*y) := by rw [← hxy]; ring
      _ ≤ p*(n*x) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_right h' hx

theorem exchange_impossible {d : ℕ} (hq : 0 < q) (hd : p ≤ d-1) :
    (d:ℝ)+1 ≠ (p:ℝ)/q := by
  have h : p ≤ d := by omega
  apply ne_of_gt
  apply lt_of_le_of_lt (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hq : (1:ℝ) ≤ q))
  exact lt_of_le_of_lt (Nat.cast_le.mpr h) (by linarith)

end FixedCatalystBridge
