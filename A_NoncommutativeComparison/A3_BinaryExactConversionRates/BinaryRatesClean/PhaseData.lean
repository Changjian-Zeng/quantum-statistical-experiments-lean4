import PolynomialRange
import SymEvaluation

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

def PhaseOrder (m : ℕ) (f : FieldSpace D) : Prop :=
  ∀ (z : D → ℂ), star z ⬝ᵥ z = 1 → ∀ c : ℂ, ‖c‖ = 1 → f (c • z) = c^m * f z

def phaseError (m : ℕ) (f : FieldSpace D) (x z : D → ℂ) : ℝ :=
  ‖(star z ⬝ᵥ x)^m * f z - f x‖

variable [DecidableEq D]

def avgWord (m n : ℕ) (f : FieldSpace D) (x : D → ℂ) : ℂ :=
  (sizeAt D n : ℂ) * ∫ z, ((axisCoord x z ^ n : ℝ) : ℂ) *
    ((star z ⬝ᵥ x)^m * f z) ∂directions D

end SphereMoments
#print axioms SphereMoments.PhaseOrder
#print axioms SphereMoments.phaseError
#print axioms SphereMoments.avgWord
