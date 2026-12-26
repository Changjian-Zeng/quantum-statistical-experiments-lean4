import FiniteSymbol
import AxisTail

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

open MvPolynomial

variable [DecidableEq D]

def levelMean (g : (D → ℂ) → ℝ) (n : ℕ) (x : D → ℂ) : ℝ :=
  sizeAt D n * ∫ z, axisCoord x z ^ n * g z ∂directions D

def score (x y z : D → ℂ) (n : ℕ) : ℝ :=
  axisCoord x z ^ n * (((n:ℝ)+1)*axisCoord y z - axisCoord x z)

def defect (x y z : D → ℂ) (n : ℕ) : ℝ :=
  axisCoord x z ^ n * ((1 - axisCoord x z) - ((Fintype.card D : ℝ)-1) * axisCoord y z)

def shiftScore (x y z : D → ℂ) (n : ℕ) : ℝ :=
  axisCoord x z ^ n * (((n:ℝ)+Fintype.card D)*axisCoord y z - 1)

def scaleAt (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) : ℝ :=
  ((n:ℝ)+1)*sizeAt D (n+1)

def momentAt (g : (D → ℂ) → ℝ) (x y : D → ℂ) (n : ℕ) : ℝ :=
  scaleAt D n * ∫ z, score x y z n * g z ∂directions D

def shiftAt (g : (D → ℂ) → ℝ) (x y : D → ℂ) (n : ℕ) : ℝ :=
  scaleAt D n * ∫ z, shiftScore x y z n * g z ∂directions D

def FramePair (x y : D → ℂ) : Prop :=
  star x ⬝ᵥ x = 1 ∧ star x ⬝ᵥ y = 0 ∧ star y ⬝ᵥ y = 1

def Invariant (g : (D → ℂ) → ℝ) : Prop :=
  ∀ x, star x ⬝ᵥ x = 1 → ∀ c : ℂ, ‖c‖ = 1 → g (c • x) = g x

def ShiftTest (g : (D → ℂ) → ℝ) : Prop :=
  ∃ᶠ n : ℕ in atTop, ∀ x y, FramePair x y → -1 ≤ shiftAt g x y n

theorem scale_nonneg (D : Type) [Fintype D] [DecidableEq D] (n : ℕ) : 0 ≤ scaleAt D n := by
  unfold scaleAt sizeAt; positivity

end SphereCalculus
#print axioms SphereCalculus.levelMean
#print axioms SphereCalculus.score
#print axioms SphereCalculus.defect
#print axioms SphereCalculus.shiftScore
#print axioms SphereCalculus.scaleAt
#print axioms SphereCalculus.momentAt
#print axioms SphereCalculus.shiftAt
#print axioms SphereCalculus.FramePair
#print axioms SphereCalculus.Invariant
#print axioms SphereCalculus.ShiftTest
#print axioms SphereCalculus.scale_nonneg
