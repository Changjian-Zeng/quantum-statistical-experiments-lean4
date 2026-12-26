import QuantumCommon.Core

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type}

/-- A Hermitian two-column effect with separate diagonal weights. -/
def unequalEffect (a b : F → ℂ) (s t : ℝ) (c : ℂ) : Matrix F F ℂ :=
  (s:ℂ) • vecProj a + (t:ℂ) • vecProj b + c • Matrix.vecMulVec a (star b) +
    (star c) • Matrix.vecMulVec b (star a)

end QuantumCommon
