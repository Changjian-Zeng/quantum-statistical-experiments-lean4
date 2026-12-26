import QuantumCommon.PairedBranch

/-! A faithful experiment on three labels and a classical auxiliary
whose supports meet pairwise but have empty common intersection. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

def triVec (i j : Fin 3) : ℂ := if i = j then 0 else 1

def triX (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (5:ℂ)⁻¹ • (1 + vecProj (triVec i))

def triD (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (2:ℂ)⁻¹ • diagonal (triVec i)

end QuantumCommon
