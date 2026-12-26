import QuantumCommon.EdgeRegionScalar

/-! Minimum of a continuous weight times the two-atom overlap profile.
Each atom contributes zero whenever either of its masses is zero,
including at the two endpoint orders. -/
noncomputable section
namespace QuantumCommon

def bernMinimum (w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  sInf ((fun s => w s * (edgeSeg p.1 p.2 s + edgeSeg (1-p.1) (1-p.2) s)) ''
    Set.Icc (0:ℝ) 1)

end QuantumCommon
