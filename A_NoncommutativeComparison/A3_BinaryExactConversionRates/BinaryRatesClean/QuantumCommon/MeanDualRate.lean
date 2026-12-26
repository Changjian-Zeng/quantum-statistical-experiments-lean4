import QuantumCommon.MeanRateLimit

/-! A nonconstant multiplicative statistic attaining equality on a
block certifies its optimal slope. Reciprocal least upper bounds force
the log identity even if either statistic is equal to one. -/
namespace QuantumCommon
open Real
set_option maxHeartbeats 800000

theorem mean_power_strict {a b : ℝ} {n m : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : 1 < a ∨ 1 < b) (hn : 0 < n) (hm : 0 < m)
    (he : a^n = b^m) : 1 < a ∧ 1 < b := by
  rcases hne with g|g
  · refine ⟨g,?_⟩
    rcases hb.eq_or_lt with h|h
    · have hp := pow_lt_pow_right₀ g hn
      rw [pow_zero,he,← h,one_pow] at hp
      exact False.elim (lt_irrefl _ hp)
    · exact h
  · refine ⟨?_,g⟩
    rcases ha.eq_or_lt with h|h
    · have hp := pow_lt_pow_right₀ g hm
      rw [pow_zero,← he,← h,one_pow] at hp
      exact False.elim (lt_irrefl _ hp)
    · exact h

theorem mean_power_lub {F : ℕ → ℕ → Prop} {a b : ℝ} {n m : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : 1 < a ∨ 1 < b) (hn : 0 < n) (hm : 0 < m)
    (he : a^n = b^m) (hf : ∀ k l, F k l → b^l ≤ a^k)
    (hl : ∀ z ∈ upperBounds (eventualRates F), (m:ℝ)/n ≤ z) :
    IsLUB (eventualRates F) ((m:ℝ)/n) := by
  have hb' := (mean_power_strict ha hb hne hn hm he).2
  have e := congrArg Real.log he
  rw [log_pow,log_pow] at e
  have hq : (m:ℝ)/n = log a / log b := by
    rw [div_eq_div_iff (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (log_pos hb').ne']
    linarith only [e]
  refine ⟨?_,fun z hz => hl z hz⟩
  rw [hq]
  exact mean_log_upper hb' hf

theorem mean_log_comparison {F : ℕ → ℕ → Prop} {a b r : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hf : ∀ k l, F k l → b^l ≤ a^k)
    (hl : IsLUB (eventualRates F) r) : r * log b ≤ log a := by
  rcases hb.eq_or_lt with e|g
  · rw [← e,log_one,mul_zero]
    exact log_nonneg ha
  · exact (le_div_iff₀ (log_pos g)).mp (hl.2 (mean_log_upper g hf))

theorem mean_reciprocal_lub {F G : ℕ → ℕ → Prop} {a b r : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : 0 < r)
    (hf : ∀ k l, F k l → b^l ≤ a^k) (hg : ∀ k l, G k l → a^l ≤ b^k)
    (hl : IsLUB (eventualRates F) r) (hk : IsLUB (eventualRates G) (1/r)) :
    log a = r * log b := by
  refine le_antisymm ?_ (mean_log_comparison ha hb hf hl)
  have h := mean_log_comparison hb ha hg hk
  rwa [one_div,inv_mul_le_iff₀ hr] at h

end QuantumCommon
