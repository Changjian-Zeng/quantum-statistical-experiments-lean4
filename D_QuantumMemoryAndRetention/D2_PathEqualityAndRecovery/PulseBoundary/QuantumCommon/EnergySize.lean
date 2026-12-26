import QuantumCommon.EnergyStirling
import QuantumCommon.EnergyFraction

/-! Uniform two-sided bounds for the size of an interior block at its own parameter. -/
noncomputable section
namespace QuantumCommon
open Real Stirling

def spinLower (δ : ℝ) := δ * √π / (stirlingSeq 1)^2

def spinUpper (δ : ℝ) := stirlingSeq 1 / ((√π)^2 * δ)

variable {δ : ℝ} {b n : ℕ}

theorem spin_lower_pos (hδ : 0 < δ) : 0 < spinLower δ := by
  have h : 0 < stirlingSeq 1 := stirlingSeq'_pos 0
  unfold spinLower
  positivity

theorem spin_upper_pos (hδ : 0 < δ) : 0 < spinUpper δ := by
  have h : 0 < stirlingSeq 1 := stirlingSeq'_pos 0
  unfold spinUpper
  positivity

private theorem spin_seq_range {m : ℕ} (hm : 0 < m) :
    √π ≤ stirlingSeq m ∧ stirlingSeq m ≤ stirlingSeq 1 := by
  refine ⟨sqrt_pi_le_stirlingSeq hm.ne', ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact stirlingSeq'_antitone (Nat.zero_le k)

theorem spin_size (hδ : 0 < δ) (hb : 0 < b) (hn : 2*b ≤ n)
    (hl : δ ≤ (b : ℝ)/n) (hr : (b : ℝ)/n ≤ 1/2-δ) :
    spinLower δ ≤ √(n : ℝ) * spinWeight ((b : ℝ)/n) n b 0 ∧
      √(n : ℝ) * spinWeight ((b : ℝ)/n) n b 0 ≤ spinUpper δ := by
  have hbn : b < n := by omega
  obtain ⟨h₁,h₂⟩ := spin_fraction_range hδ hb hn hr
  obtain ⟨h₃,h₄⟩ := spin_root_range hδ hl hr
  obtain ⟨hn₁,hn₂⟩ := spin_seq_range (hb.trans hbn)
  obtain ⟨hb₁,hb₂⟩ := spin_seq_range hb
  obtain ⟨hd₁,hd₂⟩ := spin_seq_range (Nat.sub_pos_of_lt hbn)
  let z := (b : ℝ)/n
  let D := stirlingSeq b * stirlingSeq (n-b) * √(2*z*(1-z))
  have lo : (√π)^2 * δ ≤ D := by
    rw [sq]
    exact mul_le_mul (mul_le_mul hb₁ hd₁ (sqrt_nonneg _) ((sqrt_nonneg _).trans hb₁))
      h₃ hδ.le (mul_nonneg ((sqrt_nonneg _).trans hb₁) ((sqrt_nonneg _).trans hd₁))
  have hi : D ≤ (stirlingSeq 1)^2 := by
    rw [sq, ← mul_one (stirlingSeq 1 * stirlingSeq 1)]
    exact mul_le_mul (mul_le_mul hb₂ hd₂ ((sqrt_nonneg _).trans hd₁) (stirlingSeq'_pos 0).le)
      h₄ (sqrt_nonneg _) (mul_self_nonneg _)
  have hD := lt_of_lt_of_le (by positivity : 0 < (√π)^2 * δ) lo
  have he : √(n : ℝ) * spinWeight z n b 0 = spinFraction n b * stirlingSeq n / D := by
    rw [eq_div_iff hD.ne', spinWeight, Nat.add_zero, Nat.sub_zero, spin_fraction hbn.le,
      ← spin_stirling hb hbn]
    unfold D z
    ring
  rw [he]
  constructor
  · exact div_le_div₀ (mul_nonneg (hδ.le.trans h₁) ((sqrt_nonneg _).trans hn₁))
      (mul_le_mul h₁ hn₁ (sqrt_nonneg _) (hδ.le.trans h₁)) hD hi
  · exact div_le_div₀ (stirlingSeq'_pos 0).le
      ((mul_le_of_le_one_left ((sqrt_nonneg _).trans hn₁) h₂).trans hn₂)
      (by positivity) lo

end QuantumCommon
