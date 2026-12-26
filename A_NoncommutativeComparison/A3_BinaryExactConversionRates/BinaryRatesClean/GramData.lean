import SphereBase

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open RayForms
open scoped Matrix.Norms.L2Operator
variable [DecidableEq D]

def invFirst (G A : Sq D) : Sq D := -(G⁻¹) * A * G⁻¹

def invSecond (G A B : Sq D) : Sq D :=
  (G⁻¹) * (A * G⁻¹ * A + A * G⁻¹ * A - B) * G⁻¹

def rateOne (x y : ℝ) : ℝ := -y / x^2

def rateTwo (x y z : ℝ) : ℝ := (2*y^2 - x*z) / x^3

def powerGram (m : ℕ) (z : D → ℂ) :=
  vecMulVec (pureCoord m z) (star (pureCoord m z))

def densityGram (f : (D → ℂ) → ℝ) (m : ℕ) : Sq (↥(typeSet D m)) :=
  ∫ z, f z • powerGram m z ∂directions D

def axisCoord (x z : D → ℂ) : ℝ := ‖star x ⬝ᵥ z‖^2

end SphereMoments
#print axioms SphereMoments.invFirst
#print axioms SphereMoments.invSecond
#print axioms SphereMoments.rateOne
#print axioms SphereMoments.rateTwo
#print axioms SphereMoments.powerGram
#print axioms SphereMoments.densityGram
#print axioms SphereMoments.axisCoord
