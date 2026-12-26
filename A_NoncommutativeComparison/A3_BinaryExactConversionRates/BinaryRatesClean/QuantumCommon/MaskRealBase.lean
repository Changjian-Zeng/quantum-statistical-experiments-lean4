import QuantumCommon.ScaleBlock

noncomputable section
namespace QuantumCommon
open QCert

def realMass {I : Type} [Fintype I] (K L : Sq I) (s t : ℝ) : ℝ :=
  sSup (commonTraces (tiltRow K (s*t)) (tiltRow L ((s-1)*t)))

end QuantumCommon