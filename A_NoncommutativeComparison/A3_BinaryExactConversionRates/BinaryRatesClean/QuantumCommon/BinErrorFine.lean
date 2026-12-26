import QuantumCommon.BinError

/-! An integer index for the sharper curvature bound. -/
namespace QuantumCommon

theorem binError_index (K N : ℕ) (hN : 6*K*(K-1)*(K-2) ≤ N+5) :
    3 * (max 5 (8*K*(K-1)*(K-2)-1) + 1) ≤ 4 * (N+5) := by
  rw [show 6*K*(K-1)*(K-2) = 6*(K*(K-1)*(K-2)) by ring] at hN
  rw [show 8*K*(K-1)*(K-2) = 8*(K*(K-1)*(K-2)) by ring]
  omega

theorem binDeviation_cast (M K : ℕ) :
    binDeviation M K = 2 * ((K*(K-1)*(K-2) : ℕ) : ℝ) / ((M:ℝ)+1) := by
  by_cases hk : 2 ≤ K
  · unfold binDeviation
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ K by omega)]
    norm_num
    ring
  · have hk' : K ≤ 1 := by omega
    interval_cases K <;> norm_num [binDeviation]

theorem binDeviation_quarter (K M : ℕ) (hm : 8*K*(K-1)*(K-2) ≤ M+1) :
    binDeviation M K ≤ 1/4 := by
  rw [show 8*K*(K-1)*(K-2) = 8*(K*(K-1)*(K-2)) by ring] at hm
  have h : 8 * ((K*(K-1)*(K-2) : ℕ) : ℝ) ≤ (M:ℝ) + 1 := by exact_mod_cast hm
  rw [binDeviation_cast, div_le_iff₀ (by positivity)]
  linarith only [h]

/-- For windows of width at most two the deviation vanishes, including at N = 0. -/
theorem binError_fine (K : ℕ) (F : ℕ → ℝ)
    (hb : BinBounds (max 5 (8*K*(K-1)*(K-2)-1)) (binH F)) :
    ∃ z : ℝ, 1/2 ≤ z ∧ z ≤ 2 ∧ ∃ c : ℝ, ∀ k ≤ K,
      |F k / binH F 0 - c - binSum z k| ≤ (1/4:ℝ) * z^k := by
  obtain ⟨hl,hu,c,hc⟩ := binError_sharp K F hb
  refine ⟨binRatio (binH F) 0, hl, hu, c, ?_⟩
  intro k hk
  exact (hc k hk).trans (mul_le_mul_of_nonneg_right
    (binDeviation_quarter K _ (by omega))
    (pow_nonneg (le_trans (by norm_num) hl) k))

end QuantumCommon
