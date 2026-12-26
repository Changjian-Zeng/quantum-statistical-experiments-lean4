import QuantumCommon.Core

/-! Binary testing risk for two rows on the same finite outcome space. -/
noncomputable section
namespace QuantumCommon

def readoutRisk {I : Type} [Fintype I] (P Q : I → ℝ) (u : ℝ) : ℝ :=
  ∑ l, min (P l) (u * Q l)

theorem readout_risk_nonneg {I : Type} [Fintype I] {P Q : I → ℝ}
    (hP : ∀ l, 0 ≤ P l) (hQ : ∀ l, 0 ≤ Q l) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ readoutRisk P Q u :=
  Finset.sum_nonneg fun l _ => le_min (hP l) (mul_nonneg hu (hQ l))

end QuantumCommon
