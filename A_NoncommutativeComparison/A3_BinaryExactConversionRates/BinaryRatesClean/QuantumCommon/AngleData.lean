import QuantumCommon.Pairs

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory

def angleLaw (s : ℝ) (i : Fin 2) : Fin 3 → ℝ := ![![s,1-s,0],![s,0,1-s]] i

def angleWords (s : ℝ) (n : ℕ) (i : Fin 2) :=
  tensorPowerMat (diagLaw (angleLaw s i)) n

end QuantumCommon
