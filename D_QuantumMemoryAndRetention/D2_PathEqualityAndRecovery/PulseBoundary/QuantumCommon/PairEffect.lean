import QuantumCommon.Core

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Kronecker
variable {k d a r : ℕ} {c : ℂ}

variable {F : Type}

/-- A Hermitian two-column effect with equal diagonal weights. -/
def pairEffect (a b : F → ℂ) (δ : ℝ) (c : ℂ) : Matrix F F ℂ :=
  (δ:ℂ) • vecProj a + (δ:ℂ) • vecProj b + c • Matrix.vecMulVec a (star b) +
    (star c) • Matrix.vecMulVec b (star a)

end QuantumCommon
