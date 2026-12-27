import ChFilterCost

namespace ChebyshevSelector

open Polynomial Polynomial.Chebyshev Real Finset

theorem filter_cost {m K : ℕ} (hK : 0 < K) (hm : 2*K ≤ m) :
    ((FilterRounds m K * (2 * FilterSteps m (K-K/3)) +
      ∑ i ∈ range K, 2 * FilterSteps m (i+1) : ℕ) : ℝ) ≤
      1400 * Real.sqrt ((m:ℝ)*K) * Real.log (Real.exp 1*m/K) := by
  have hk : K ≤ m := by omega
  have hs := Real.sqrt_nonneg ((m:ℝ)*K)
  have ht := mul_le_mul_of_nonneg_left (filter_log_ge_one hK hk) hs
  rw [Nat.cast_add]
  linarith only [warm_cost hK hk,exact_cost hk,hs,ht]

end ChebyshevSelector
