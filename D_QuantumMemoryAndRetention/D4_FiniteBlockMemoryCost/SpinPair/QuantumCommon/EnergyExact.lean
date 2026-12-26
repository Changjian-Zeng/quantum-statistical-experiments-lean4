import QuantumCommon.EnergyTail
import QuantumCommon.EnergyShift

/-! Threshold scaling with exact normalization. -/
namespace QuantumCommon

variable {p t : ℝ} {n b i : ℕ}

theorem spin_exact_scale (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n)
    (hb : 2*b ≤ n) (hi : i ≤ n-2*b)
    (h : spinEnergy p n b + spinSlope p * (i : ℝ) ≤ t) :
    1 ≤ Real.sqrt n * Real.exp t * spinWeight p n b i := by
  have hs : 0 < Real.sqrt n := by positivity
  rw [spin_weight_energy hp hq hn hb hi, mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hs.ne',
    ← Real.exp_add, Real.one_le_exp_iff]
  linarith

theorem spin_exact_tail (S : Finset ℕ)
    (hp : 0 < p) (hq : p < 1/2) (hn : 0 < n) (hb : 2*b ≤ n)
    (hi : ∀ i ∈ S, i ≤ n-2*b)
    (ht : ∀ i ∈ S, t ≤ spinEnergy p n b + spinSlope p * (i : ℝ)) :
    ∑ i ∈ S, spinWeight p n b i ≤ Real.exp (-t) / (Real.sqrt n * (1-p/(1-p))) := by
  refine (spin_weight_tail S hp hq hb hi ht).trans_eq ?_
  rw [spin_weight_energy hp hq hn hb (Nat.zero_le _), Nat.cast_zero, mul_zero, add_zero,
    div_mul_eq_mul_div, ← Real.exp_add, show -spinEnergy p n b + (spinEnergy p n b - t) = -t by ring, div_div]

end QuantumCommon
