import QuantumCommon.WinBase

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory QCert

variable {I : Type} [Fintype I]

def winScore (S Z : Sq I) : ℝ := (S * Z).trace.re

def winSolve (S R : Sq I) (v : ℝ) (Z : Sq I) : Prop :=
  Z * S + (v:ℂ) • (R * Z) = S

end QuantumCommon
