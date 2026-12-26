import QuantumCommon.WinPolySlope
import QuantumCommon.WinSlopeBound

noncomputable section
namespace QuantumCommon
open Real

variable {r L s t : ℝ}

theorem winPoly_move (hr : 1 < r)
    (hs : 0 ≤ s ∧ 0 ≤ t ∨ s ≤ 0 ∧ t ≤ 0)
    (h₁ : (2*L+log r)*|s-t| ≤ 1)
    (h₂ : (2*L+log r)^2 * exp 1 * |s-t| ≤ log r) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℝ, 0 < z → -L-log r ≤ log z → log z ≤ L →
      winSlope (d*z) t ≤ winSlope (d*r*z) s ∧
      winSlope (d*z) s ≤ winSlope (d*r*z) t := by
  have hr' := zero_lt_one.trans hr
  rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · let d := exp L*r
    have hd : 0 < d := by unfold d; positivity
    have he : log d = L + log r := by
      rw [show d = exp L*r from rfl,log_mul (exp_pos _).ne' hr'.ne',log_exp]
    refine ⟨d,hd,fun z hz hl hu => ?_⟩
    have hx : log (d*z) = log d + log z := log_mul hd.ne' hz.ne'
    have hy : log (d*r*z) = log d + log r + log z := by
      rw [log_mul (mul_pos hd hr').ne' hz.ne',log_mul hd.ne' hr'.ne']
    have h0 : 0 ≤ log (d*z) := by linarith
    have hL : log (d*z) ≤ 2*L + log r := by linarith
    have h3 : (2*L+log r)^2 * exp 1 * |s-t| ≤ log (d*r*z) - log (d*z) := by linarith
    constructor
    · exact winPolySlope (by positivity) (by positivity) h0 hL ha hb h₁ h3
    · exact winPolySlope (by positivity) (by positivity) h0 hL hb ha
        (by rw [abs_sub_comm]; exact h₁) (by rw [abs_sub_comm]; exact h3)
  · let d := exp (-L)/r
    have hd : 0 < d := by unfold d; positivity
    have he : log d = -L - log r := by
      rw [show d = exp (-L)/r from rfl,log_div (exp_pos _).ne' hr'.ne',log_exp]
    refine ⟨d,hd,fun z hz hl hu => ?_⟩
    have hx : log ((d*z)⁻¹) = -(log d + log z) := by
      rw [log_inv,log_mul hd.ne' hz.ne']
    have hy : log ((d*r*z)⁻¹) = -(log d + log r + log z) := by
      rw [log_inv,log_mul (mul_pos hd hr').ne' hz.ne',log_mul hd.ne' hr'.ne']
    have h0 : 0 ≤ log ((d*r*z)⁻¹) := by linarith
    have hL : log ((d*r*z)⁻¹) ≤ 2*L + log r := by linarith
    have h3 : (2*L+log r)^2 * exp 1 * |s-t| ≤ log ((d*z)⁻¹) - log ((d*r*z)⁻¹) := by linarith
    have h (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) (he : |(-b)-(-a)| = |s-t|) :
        winSlope (d*z) a ≤ winSlope (d*r*z) b := by
      have hh := winPolySlope (y := (d*z)⁻¹) (by positivity) (by positivity) h0 hL
        (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
        (by rw [abs_sub_comm,he]; exact h₁)
        (by rw [abs_sub_comm,he]; exact h3)
      rw [winSlope_reflect (by positivity), winSlope_reflect (by positivity), neg_le_neg_iff] at hh
      exact hh
    exact ⟨h t s hb ha (by rw [neg_sub_neg,abs_sub_comm]),h s t ha hb (by rw [neg_sub_neg])⟩

end QuantumCommon
