import QuantumCommon.SourcePay

/-! A single truncation shared by every threshold of a finite experiment. -/
namespace QuantumCommon
open Real

variable {n m R : ℕ} {ρ S N E₀ E : ℝ}

theorem source_terminal_le (hr : ρ < 1) (h₀ : 0 < E₀) (he : E₀ ≤ E)
    (hN : Real.log (2*((m:ℝ)+1)/(1-ρ)+Real.sqrt n) - 2*Real.log E₀ ≤ N)
    (hs : N ≤ S) :
    2*((m:ℝ)+1)*Real.exp (-N)/(1-ρ) + Real.sqrt n*Real.exp (-S) ≤ E^2 := by
  let A := 2*((m:ℝ)+1)/(1-ρ)+Real.sqrt n
  have hp := sub_pos.mpr hr
  have ha : 0 < A := by unfold A; positivity
  have hx : Real.log A + -N ≤ (2:ℕ)*Real.log E₀ := by
    norm_num
    unfold A
    linarith only [hN]
  have h := Real.exp_le_exp.mpr hx
  rw [Real.exp_add, Real.exp_log ha, Real.exp_nat_mul, Real.exp_log h₀] at h
  refine le_trans ?_ (h.trans (pow_le_pow_left₀ h₀.le he 2))
  unfold A
  rw [add_mul, div_mul_eq_mul_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hs)) (Real.sqrt_nonneg _))

theorem source_terminal_floor (hr : ρ < 1) (h₀ : 0 < E₀) (hR : (R:ℝ) ≤ S/2)
    (hS : Real.log (2*((m:ℝ)+1)/(1-ρ)+Real.sqrt n) - 2*Real.log E₀ + 1 ≤ S/2) :
    R ≤ ⌊S/2⌋₊ ∧ (⌊S/2⌋₊:ℝ) ≤ S/2 ∧
    ∀ E ≥ E₀, 2*((m:ℝ)+1)*Real.exp (-(⌊S/2⌋₊:ℝ))/(1-ρ) +
      Real.sqrt n*Real.exp (-S) ≤ E^2 := by
  have hs := (Nat.cast_nonneg _).trans hR
  have hf := Nat.floor_le hs
  refine ⟨Nat.le_floor hR, hf, fun E he => source_terminal_le hr h₀ he ?_ (by linarith)⟩
  linarith only [hS,Nat.lt_floor_add_one (S/2)]

theorem source_common_floor (hr : ρ < 1) {e L b : ℝ}
    (he : 0 < e) (hL : 0 < L) (hb : 1 ≤ b) (hR : (R:ℝ) ≤ S/2)
    (hS : Real.log (2*((m:ℝ)+1)/(1-ρ)+Real.sqrt n) -
      2*Real.log (e*L*Real.sqrt b) + 1 ≤ S/2) :
    R ≤ ⌊S/2⌋₊ ∧ (⌊S/2⌋₊:ℝ) ≤ S/2 ∧
    ∀ l ≥ L, 2*((m:ℝ)+1)*Real.exp (-(⌊S/2⌋₊:ℝ))/(1-ρ) +
      Real.sqrt n*Real.exp (-S) ≤ (e*l*Real.sqrt b)^2 := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨h₁,h₂,h₃⟩ := source_terminal_floor hr (by positivity) hR hS
  exact ⟨h₁,h₂,fun l hl => h₃ _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl he.le) (Real.sqrt_nonneg _))⟩

end QuantumCommon
