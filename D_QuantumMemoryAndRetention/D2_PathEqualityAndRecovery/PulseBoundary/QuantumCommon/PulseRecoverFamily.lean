import QuantumCommon.Choi

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def pulseFamily (K : CPTPMap ι κ) (R : Matrix ι ι ℂ)
    (U : ℂ → Matrix ι ι ℂ) (J : ℂ → Matrix κ κ ℂ)
    (z : ℂ) (j : Fin K.krausLen) := J z * K.kraus j * U z * CFC.sqrt R

end QuantumCommon
