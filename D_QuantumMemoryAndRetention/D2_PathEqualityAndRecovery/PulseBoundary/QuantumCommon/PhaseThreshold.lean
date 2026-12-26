import QuantumCommon.PhaseProfile

noncomputable section
namespace QuantumCommon
open Real

def phaseThreshold (l u : ℝ) : ℝ :=
  max (u*(4*π)^2/l) ((4*u*(4*π)^3)^2/l^3)

theorem phase_threshold_pos {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    0 < phaseThreshold l u := by unfold phaseThreshold; positivity

theorem phase_large {n l u d V R : ℝ} (hn : 0 < n) (hl : 0 < l) (hu : 0 < u)
    (hd : 0 < d) (hdu : d ≤ u) (hv : n*√d*l ≤ V) (hr : R ≤ n*u)
    (hm : phaseThreshold l u ≤ n*(√d)^3) :
    phaseWidth V ≤ 1 ∧ R * phaseWidth V ^ 3 ≤ 1/4 := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  rw [div_le_iff₀ hl, pow_succ (√d) 2, Real.sq_sqrt hd.le] at h₁
  rw [div_le_iff₀ (pow_pos hl _)] at h₂
  have hv' : 0 < V := lt_of_lt_of_le (by positivity) hv
  constructor
  · rw [phaseWidth, div_le_iff₀ (by positivity), one_mul]
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hv
    apply (mul_le_mul_iff_right₀ hu).mp
    exact h₁.trans (by
      linarith only [mul_le_mul_of_nonneg_right hdu (show 0 ≤ n * √d * l by positivity)])
  · refine le_trans (mul_le_mul_of_nonneg_right hr (by unfold phaseWidth; positivity)) ?_
    rw [phaseWidth, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = n^2/16 * (4*u*(4*π)^3)^2 := by ring
      _ ≤ n^2/16 * (n*(√d)^3*l^3) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = (1/4)^2 * (n*√d*l)^3 := by ring
      _ ≤ (1/4)^2 * V^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hv 3) (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hv'.le]

end QuantumCommon
