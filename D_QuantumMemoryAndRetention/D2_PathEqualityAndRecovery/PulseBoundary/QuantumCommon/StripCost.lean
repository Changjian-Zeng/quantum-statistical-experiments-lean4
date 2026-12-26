import QuantumCommon.ArcGap
import QuantumCommon.PhaseProfile

noncomputable section
namespace QuantumCommon

def stripCost (p q x y z t f : ℝ) :=
  (1-2*z)*phaseRate x y (arcCut p z t) (arcCut q z f)

end QuantumCommon
