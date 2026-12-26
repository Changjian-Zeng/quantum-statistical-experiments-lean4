import QuantumCommon.GapPhase

/-! A product of phase differences and a truncated binomial expansion. -/
noncomputable section
namespace QuantumCommon

def gapResidual (u : ℝ) (S : Finset ℝ) (x : ℝ) : ℂ :=
  ∏ y ∈ S, (1 - gapPhase (u * (x - y)))

def gapMajor (m : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range m, (Nat.choose (2*m) r : ℂ) * z^r * (1-z)^(2*m-r)

end QuantumCommon
