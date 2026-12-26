import QuantumCommon.WeightProfile

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

/-- Every prescribed ratio has to occur. No order or separation is assumed. -/
def weightList {α ι : Type} [Fintype ι] (f : α → ℝ) (p : ι → ℝ)
    (Q T : Matrix ι ι ℂ) : Prop :=
  ∀ (v : ι → ℂ), v ∈ LinearMap.range T.mulVecLin → v ≠ 0 →
    ∀ s : ℝ, (∀ i, v i ≠ 0 → p i = s) →
      ∀ k, ∃ i, p i = s / f k ∧ (Q *ᵥ v) i ≠ 0

end QuantumCommon
