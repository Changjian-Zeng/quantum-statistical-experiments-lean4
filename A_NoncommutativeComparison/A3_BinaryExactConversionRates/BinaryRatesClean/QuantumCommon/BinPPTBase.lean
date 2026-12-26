import QuantumCommon.BinStartPower

/-! Positivity after transposing the input is imposed on the entire map. -/
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def binPPT (X Z : Sq I) (Y P : Sq G) : Prop :=
  ∃ T U : CPTPMap I G, (∀ A : Sq I, U.apply Aᵀ = T.apply A) ∧
    T.apply X = Y ∧ T.apply Z = P

end QuantumCommon
