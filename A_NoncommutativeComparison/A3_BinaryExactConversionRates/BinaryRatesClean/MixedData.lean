import MixDerivative
import ProfileDerivative

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

def packOne (x y : D → ℂ) (n : ℕ) (g : (D → ℂ) → ℝ) (r : ℝ)
    (u : (Unit → ℂ) × (D → ℂ)) : ℝ :=
  axisCoord x u.2 ^ n * profileOne (n + Fintype.card D) (g u.2)
    (axisCoord x u.2) (coeffR x y u.2 u.1) r

def packTwo (x y : D → ℂ) (n : ℕ) (g : (D → ℂ) → ℝ) (r : ℝ)
    (u : (Unit → ℂ) × (D → ℂ)) : ℝ :=
  axisCoord x u.2 ^ n * profileTwo (n + Fintype.card D) (g u.2)
    (axisCoord x u.2) (coeffR x y u.2 u.1) r

def shearValue (B : (D → ℂ) → ℝ) (x y : D → ℂ) (n : ℕ) (a : ℂ)
    (z : D → ℂ) : ℝ :=
  axisCoord x z ^ n * Real.log (B (shear x y a z))

def shearFamily (B : (D → ℂ) → ℝ) (x y : D → ℂ) (n : ℕ) (r : ℝ)
    (u : (Unit → ℂ) × (D → ℂ)) : ℝ :=
  shearValue B x y n ((r:ℂ) * u.1 ()) u.2

end SphereCalculus
#print axioms SphereCalculus.packOne
#print axioms SphereCalculus.packTwo
#print axioms SphereCalculus.shearValue
#print axioms SphereCalculus.shearFamily
