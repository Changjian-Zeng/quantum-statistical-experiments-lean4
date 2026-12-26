import Mathlib.Analysis.Subadditive

namespace QuantumSpectral

theorem strong_limit {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Set.Ioc (0 : ℝ) 1)
    (hm : ∀ n k, u n * u k ≤ u (n+k)) :
    Filter.Tendsto (fun n : ℕ => -Real.log (u n) / n) Filter.atTop
      (nhds (sInf {a : ℝ | ∃ n : ℕ, 0 < n ∧ -Real.log (u n) / n = a})) := by
  have hs : Subadditive (fun n => -Real.log (u n)) := by
    intro n k
    have h := Real.log_le_log (mul_pos (hu n).1 (hu k).1) (hm n k)
    rw [Real.log_mul (hu n).1.ne' (hu k).1.ne'] at h
    exact (neg_le_neg h).trans_eq (neg_add _ _)
  have hb : BddBelow (Set.range (fun n : ℕ => -Real.log (u n) / n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hu n).1.le (hu n).2)) (Nat.cast_nonneg n)
  have h := hs.tendsto_lim hb
  rw [Subadditive.lim] at h
  exact h

end QuantumSpectral
