import QuantumCommon.BlockRate

/-! A reverse supremum forces equality of every multiplicative positive
score at an attained forward block. No reverse attainment is assumed. -/
namespace QuantumCommon
open Real

theorem mean_log_upper {a b : ℝ} {F : ℕ → ℕ → Prop}
    (ha : 1 < a) (hf : ∀ i j, F i j → a^j ≤ b^i) :
    log b / log a ∈ upperBounds (eventualRates F) := by
  intro z hz
  refine eventual_le_block_bound ?_ hz.2
  rintro _ ⟨i,j,hi,h,rfl⟩
  have g := log_le_log (pow_pos (zero_lt_one.trans ha) j) (hf i j h)
  rw [log_pow,log_pow] at g
  rw [div_le_div_iff₀ (by exact_mod_cast hi : 0 < (i:ℝ)) (log_pos ha)]
  linarith only [g]

theorem mean_reverse_limit {a b : ℝ} {n m : ℕ} {F : ℕ → ℕ → Prop}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : 0 < m)
    (hf : ∀ i j, F i j → a^j ≤ b^i)
    (hr : ∀ z ∈ upperBounds (eventualRates F), (n:ℝ)/m ≤ z) :
    a^n ≤ b^m := by
  rcases ha.eq_or_lt with e|ha
  · rw [← e,one_pow]
    exact one_le_pow₀ hb
  have h := hr _ (mean_log_upper ha hf)
  rw [div_le_div_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ)) (log_pos ha)] at h
  rw [← log_le_log_iff (pow_pos (zero_lt_one.trans ha) n)
    (pow_pos (zero_lt_one.trans_le hb) m),log_pow,log_pow]
  linarith only [h]

end QuantumCommon
