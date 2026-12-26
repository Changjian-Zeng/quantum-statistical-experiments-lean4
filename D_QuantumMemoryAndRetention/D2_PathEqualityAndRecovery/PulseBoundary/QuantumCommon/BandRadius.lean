import QuantumCommon.BandCenter

noncomputable section
namespace QuantumCommon
open Real

def bandRad (J γ W f : ℝ) : ℝ := √(-log (f/J) / γ * W^2)

theorem band_radius_iff {J γ W f d : ℝ} (hJ : 0 < J) (hγ : 0 < γ)
    (hW : W ≠ 0) (hf : 0 < f) :
    f ≤ J * Real.exp (-γ * (d/W)^2) ↔ f ≤ J ∧ |d| ≤ bandRad J γ W f := by
  have h₂ : 0 < W^2 := sq_pos_of_ne_zero hW
  have hconv : f ≤ J * Real.exp (-γ * (d/W)^2) ↔ d^2 ≤ -log (f/J) / γ * W^2 := by
    rw [← div_le_iff₀' hJ, ← Real.log_le_iff_le_exp (div_pos hf hJ), div_pow,
      ← div_le_iff₀ h₂,le_div_iff₀ hγ]
    constructor <;> intro h <;> linarith
  refine ⟨fun h => ⟨?_,?_⟩,fun h => hconv.mpr ?_⟩
  · exact h.trans (mul_le_of_le_one_right hJ.le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (sq_nonneg _))))
  · rw [bandRad,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hconv.mp h)
  · have hn : log (f/J) ≤ 0 := Real.log_nonpos (div_pos hf hJ).le
      ((div_le_one hJ).mpr h.1)
    have hr := pow_le_pow_left₀ (abs_nonneg _) h.2 2
    rw [sq_abs,bandRad,Real.sq_sqrt (mul_nonneg
      (div_nonneg (neg_nonneg.mpr hn) hγ.le) h₂.le)] at hr
    exact hr

end QuantumCommon
