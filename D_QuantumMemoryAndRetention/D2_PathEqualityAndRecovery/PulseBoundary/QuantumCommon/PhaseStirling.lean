import QuantumCommon.PhaseProfile
import QuantumCommon.EnergySize

noncomputable section
namespace QuantumCommon
open Real Stirling

def phaseMass (h i : ℕ) : ℝ :=
  √(h:ℝ) * ((h.choose i:ℝ)*(1-(i:ℝ)/h)^(h-i)*((i:ℝ)/h)^i)

private theorem phase_seq {m : ℕ} (hm : 0 < m) :
    √π ≤ stirlingSeq m ∧ stirlingSeq m ≤ stirlingSeq 1 := by
  refine ⟨sqrt_pi_le_stirlingSeq hm.ne', ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact stirlingSeq'_antitone (Nat.zero_le k)

theorem phase_mass_range {h i : ℕ} {a : ℝ} (ha : 0 < a) (h₀ : 0 < i) (hi : i < h)
    (hl : a ≤ (i:ℝ)/h) (hu : (i:ℝ)/h ≤ 1-a) :
    spinLower 1 ≤ phaseMass h i ∧ phaseMass h i ≤ spinUpper a := by
  let x := (i:ℝ)/h
  have hx := ha.trans_le hl
  have hx' : 0 < 1-x := by unfold x; linarith
  have hs : a ≤ √(2*x*(1-x)) := by
    apply Real.le_sqrt_of_sq_le
    have hx'' : a ≤ 1-x := by unfold x; linarith
    nlinarith only [mul_le_mul hl hx'' ha.le hx.le, sq_nonneg a]
  have hs' : √(2*x*(1-x)) ≤ 1 := Real.sqrt_le_iff.mpr
    ⟨zero_le_one,by nlinarith [sq_nonneg (x-1/2)]⟩
  obtain ⟨hn₁,hn₂⟩ := phase_seq (h₀.trans hi)
  obtain ⟨hb₁,hb₂⟩ := phase_seq h₀
  obtain ⟨hd₁,hd₂⟩ := phase_seq (Nat.sub_pos_of_lt hi)
  let D := stirlingSeq i * stirlingSeq (h-i) * √(2*x*(1-x))
  have lo : (√π)^2 * a ≤ D := by
    rw [sq]
    exact mul_le_mul (mul_le_mul hb₁ hd₁ (sqrt_nonneg _) ((sqrt_nonneg _).trans hb₁))
      hs ha.le (mul_nonneg ((sqrt_nonneg _).trans hb₁) ((sqrt_nonneg _).trans hd₁))
  have up : D ≤ (stirlingSeq 1)^2 := by
    rw [sq, ← mul_one (stirlingSeq 1 * stirlingSeq 1)]
    exact mul_le_mul (mul_le_mul hb₂ hd₂ ((sqrt_nonneg _).trans hd₁) (stirlingSeq'_pos 0).le)
      hs' (sqrt_nonneg _) (mul_self_nonneg _)
  have hD := lt_of_lt_of_le (by positivity : 0 < (√π)^2 * a) lo
  have he : phaseMass h i = stirlingSeq h / D := (eq_div_iff hD.ne').mpr (spin_stirling h₀ hi)
  rw [he,spinLower,one_mul,spinUpper]
  exact ⟨div_le_div₀ ((sqrt_nonneg _).trans hn₁) hn₁ hD up,
    div_le_div₀ (stirlingSeq'_pos 0).le hn₂ (by positivity) lo⟩

theorem phase_choose_exp {h i : ℕ} (h₀ : 0 < i) (hi : i < h) :
    (h.choose i:ℝ) = phaseMass h i / √h * exp (h * phaseEntropy ((i:ℝ)/h)) := by
  have hh := h₀.trans hi
  have hp : 0 < (h:ℝ) := by positivity
  have hx : 0 < (i:ℝ)/h := by positivity
  have hx' : 0 < 1-(i:ℝ)/h := sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast hi))
  have he : -((h:ℝ) * phaseEntropy ((i:ℝ)/h)) =
      ((h-i:ℕ):ℝ) * log (1-(i:ℝ)/h) + i * log ((i:ℝ)/h) := by
    rw [phaseEntropy, Nat.cast_sub hi.le]
    field_simp
    ring
  have hh' := congrArg exp he
  rw [exp_add,exp_nat_mul,exp_nat_mul,exp_log hx',exp_log hx] at hh'
  rw [phaseMass, mul_div_cancel_left₀ _ (by positivity : √(h:ℝ) ≠ 0), mul_assoc
    (h.choose i:ℝ), ← hh', mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

end QuantumCommon
