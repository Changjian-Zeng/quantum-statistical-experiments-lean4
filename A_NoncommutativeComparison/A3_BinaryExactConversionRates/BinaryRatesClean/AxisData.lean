import SphereTransport

noncomputable section
namespace CircleLimits
open Matrix Real QCert QuantumCommon BlockDiagMemory JointGrid SingleSign CongruentForms
open TraceStates PeakForms ExteriorPowers
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1800000

variable {L D E : Type} {I : Type*} {p : I → L → ℝ} {h : I → ℝ} {w : L → ℝ}
variable {a b r t : ℝ}

open MeasureTheory
variable [Fintype D] [DecidableEq D] 

def axis (x : D → ℂ) : Sq D := vecMulVec x (star x)

def axial (x : D → ℂ) (t : ℝ) : Sq D :=
  axis x + exp t • (1 - axis x)

def axialTest (x : D → ℂ) (b : (D → ℂ) → ℝ) (m : ℕ) (z : D → ℂ) : ℝ :=
  ‖star x ⬝ᵥ z‖ ^ (2*m) / (b z)^m

end CircleLimits
#print axioms CircleLimits.axis
#print axioms CircleLimits.axial
#print axioms CircleLimits.axialTest
