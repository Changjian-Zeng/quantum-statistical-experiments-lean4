import QuantumCommon.WinBase

noncomputable section
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder

/-- The two signs of the moment comparison use the same effects and scale. -/
def WinMoment {I U V : Type} [Fintype U] [Fintype V]
    (P : U → Sq I) (Q : V → Sq I) (x : U → ℝ) (y : V → ℝ) (c : ℝ) : Prop :=
  ∀ s : ℝ, -1 ≤ s → s ≤ 1 → s ≠ 0 →
    (s⁻¹ • (binEval P (fun i => (x i)^(-s)) -
      (c^(-s)) • binEval Q (fun j => (y j)^(-s)))).PosSemidef

end QuantumCommon
