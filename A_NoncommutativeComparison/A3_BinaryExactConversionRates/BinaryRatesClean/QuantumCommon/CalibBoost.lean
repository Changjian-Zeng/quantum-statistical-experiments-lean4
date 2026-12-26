import QuantumCommon.SynthesisCore
import Mathlib.Analysis.SpecificLimits.Normed

/-! Amplification of two separated binary response probabilities. -/
namespace QuantumCommon
open Filter Topology

theorem repeated_failure_upper {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (k : ℕ) :
    (1 - x)^k ≤ 1 / (1 + k * x) := by
  apply (le_div_iff₀ (by positivity : 0 < 1 + k * x)).mpr
  calc
    _ ≤ (1 - x)^k * (1 + x)^k :=
      mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) k)
        (pow_nonneg (sub_nonneg.mpr hu) k)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hu) (by positivity)) (by nlinarith)

/-- Use n+1 independent trials per test to preserve an exactly vanishing
response. The same number of repeated tests separates both probabilities. -/
theorem amplify_gap {a b : ℝ} (hb : 0 ≤ b) (h : b < a) (ha : a ≤ 1) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧
      Tendsto (fun n => (1 - a^(n+1))^(m n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (1 - b^(n+1))^(m n)) atTop (𝓝 1) := by
  have ha0 := hb.trans_lt h
  let m (n : ℕ) := ⌊(n : ℝ) / a^(n+1)⌋₊ + 1
  refine ⟨m, fun _ => Nat.succ_pos _, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
    · exact fun n => pow_nonneg (sub_nonneg.mpr (pow_le_one₀ ha0.le ha)) _
    intro n
    have hd : (n : ℝ) ≤ (m n : ℝ) * a^(n+1) := by
      rw [← div_le_iff₀ (by positivity : 0 < a^(n+1))]
      simpa only [m,Nat.cast_add,Nat.cast_one] using
        (Nat.lt_floor_add_one ((n : ℝ) / a^(n+1))).le
    refine (repeated_failure_upper (by positivity) (pow_le_one₀ ha0.le ha) _).trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · have hr : b / a < 1 := (div_lt_one ha0).mpr h
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * (b / a)^(n+1) + b^(n+1))
        atTop (𝓝 0) := by
      have t := (tendsto_self_mul_const_pow_of_lt_one (by positivity) hr).mul_const (b / a)
      have s := (tendsto_pow_atTop_nhds_zero_of_lt_one hb (h.trans_le ha)).mul_const b
      simpa only [pow_succ,mul_assoc,zero_mul,add_zero] using t.add s
    have ht' := ht.const_sub 1
    rw [sub_zero] at ht'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds
    · intro n
      have hm : (m n : ℝ) ≤ (n : ℝ) / a^(n+1) + 1 := by
        simp only [m,Nat.cast_add,Nat.cast_one]
        exact add_le_add_left (Nat.floor_le (by positivity)) 1
      have hd : (m n : ℝ) * b^(n+1) ≤ (n : ℝ) * (b/a)^(n+1) + b^(n+1) := by
        refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ b^(n+1))).trans_eq ?_
        rw [div_pow, add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
      have hp := one_add_mul_le_pow (a := -(b^(n+1)))
        (by linarith [pow_le_one₀ hb (h.le.trans ha) (n := n+1)]) (m n)
      rw [← sub_eq_add_neg] at hp
      linarith
    · intro n
      exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hb (h.le.trans ha))) (by simp; positivity)

end QuantumCommon
