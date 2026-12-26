import QuantumCommon.ParallelUpper

noncomputable section
namespace QuantumCommon
open QCert

def walkMass {I : Type} [Fintype I] (K L : Sq I) (j : ℤ) : ℝ :=
  sSup (commonTraces ((((2:ℝ)^j):ℂ) • K) ((((2:ℝ)^(-j)):ℂ) • L))

end QuantumCommon