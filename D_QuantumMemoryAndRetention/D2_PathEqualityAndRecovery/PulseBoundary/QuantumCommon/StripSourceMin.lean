import QuantumCommon.StripCost
import QuantumCommon.StripDomain

noncomputable section
namespace QuantumCommon

def stripMinimum (p q c s V r F w : ℝ) (z : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, stripZone V w x → stripZone V w y → |z x y-r| ≤ F/w ∧
    ∀ a : ℝ, |a-r| ≤ F/w → stripCost p q c s (z x y) x y ≤ stripCost p q c s a x y

end QuantumCommon
