import QuantumCommon.DriftBounds

noncomputable section
namespace QuantumCommon
open Real

variable {X Y : ℝ}

/-- Conversion from a positive quadratic model to its three-halves power.
    No derivative at the zero boundary is required. -/
theorem drift_power (hX : 0 ≤ X) (hXY : X ≤ Y) :
    (Y-X)*√Y ≤ Y*√Y-X*√X ∧
    Y*√Y-X*√X ≤ 2*(Y-X)*√Y := by
  have hs := Real.sqrt_le_sqrt hXY
  have he : X ≤ (√Y+√X)*√Y := by
    rw [add_mul,Real.mul_self_sqrt (hX.trans hXY)]
    exact hXY.trans (le_add_of_nonneg_right (by positivity))
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs hX]
  · have ht := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hs)
    rw [mul_right_comm _ (√Y),← sq_sub_sq, Real.sq_sqrt (hX.trans hXY),
      Real.sq_sqrt hX] at ht
    linarith only [ht]

theorem drift_root_pair (hX : 0 ≤ X) (hXY : X ≤ Y) :
    (√X + √(Y-X))/2 ≤ √Y ∧ √Y ≤ √X + √(Y-X) := by
  have hd := sub_nonneg.mpr hXY
  constructor
  · linarith only [Real.sqrt_le_sqrt hXY,Real.sqrt_le_sqrt (sub_le_self Y hX)]
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (hX.trans hXY), add_sq,Real.sq_sqrt hX,Real.sq_sqrt hd]
    linarith only [show 0 ≤ √X*√(Y-X) by positivity]

theorem drift_root_term {a w μ d : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (hμ : 0 ≤ μ) :
    √(a/w^2) + √(μ/2*d^2) = √a/w + √(μ/2)*|d| := by
  rw [Real.sqrt_div ha,Real.sqrt_sq hw.le,Real.sqrt_mul (by positivity : 0 ≤ μ/2),
    Real.sqrt_sq_eq_abs]

end QuantumCommon
