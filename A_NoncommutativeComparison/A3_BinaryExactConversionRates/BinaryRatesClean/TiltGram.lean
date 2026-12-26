import GramData
import AxisWeight
import AngularMeasure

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

variable {x : D → ℂ} {B : (D → ℂ) → ℝ} {m : ℕ}

def weightZero (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) (t : ℝ) (z : D → ℂ) : ℝ :=
  tilt (Fintype.card D) (axisCoord x z) t / B z ^ m

def weightOne (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) (t : ℝ) (z : D → ℂ) : ℝ :=
  -drift (Fintype.card D) (axisCoord x z) t * weightZero B x m t z

def weightTwo (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) (t : ℝ) (z : D → ℂ) : ℝ :=
  (drift (Fintype.card D) (axisCoord x z) t ^ 2 - bend (Fintype.card D) (axisCoord x z) t) *
    weightZero B x m t z

def gramAt (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) (t : ℝ) :=
  densityGram (weightZero B x m t) m

def gramOne (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) (t : ℝ) :=
  densityGram (weightOne B x m t) m

def gramTwo (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) (t : ℝ) :=
  densityGram (weightTwo B x m t) m

def ProjectionBound (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → gramTwo B x m t ≤ gramOne B x m t * (gramAt B x m t)⁻¹ * gramOne B x m t

end SphereMoments
#print axioms SphereMoments.weightZero
#print axioms SphereMoments.weightOne
#print axioms SphereMoments.weightTwo
#print axioms SphereMoments.gramAt
#print axioms SphereMoments.gramOne
#print axioms SphereMoments.gramTwo
#print axioms SphereMoments.ProjectionBound
