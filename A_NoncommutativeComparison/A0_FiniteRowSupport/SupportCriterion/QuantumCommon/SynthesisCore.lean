import QuantumCommon.Obstructions

/-! Support-compatible linear maps, their mixed products and realizable effects. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
variable {ι ο τ : Type} [Fintype ι] [Fintype ο]

def FitsRows (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (K : Matrix ο ι ℂ) : Prop :=
  ∀ i v, v ∈ LinearMap.range (X i).mulVecLin → K *ᵥ v ∈ LinearMap.range (Y i).mulVecLin

def Realized (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) (E : Matrix ι ι ℂ) : Prop :=
  ∃ (p : ℕ) (K : Fin p → Matrix ο ι ℂ), (∀ t, FitsRows X Y (K t)) ∧
    ∑ t, (K t)ᴴ * K t = E

noncomputable def RowSpan (X : τ → Matrix ι ι ℂ) (Y : τ → Matrix ο ο ℂ) :
    Submodule ℂ (Matrix ι ι ℂ) :=
  Submodule.span ℂ {E | ∃ K D, FitsRows X Y K ∧ FitsRows X Y D ∧ Kᴴ * D = E}

end QuantumCommon
