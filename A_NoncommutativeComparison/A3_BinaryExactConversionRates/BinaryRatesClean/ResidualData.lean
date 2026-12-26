import DirectionAmplitude
import AxisUndo
import ResidualForm
import MixedIntegral
import GramSmooth
import ProjectionSquare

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

def residual (B : (D → ℂ) → ℝ) (x : D → ℂ) (t : ℝ) (m : ℕ)
    (j k : (Fin m → D) → ℂ) (z : D → ℂ) : ℝ :=
  amplitude z m (k + (drift (Fintype.card D) (axisCoord x z) t : ℂ) • j) / B z ^ m -
    bend (Fintype.card D) (axisCoord x z) t * (amplitude z m j / B z ^ m)

def residualAt (B : (D → ℂ) → ℝ) (x : D → ℂ) (t : ℝ) (m : ℕ) : Prop :=
  ∀ j, symmetricWord D m j → ∃ k, symmetricWord D m k ∧
    (∫ z, residual B x t m j k z * density (axial x t) z ∂directions D) ≤ 0

def StaticBound (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ) : Prop :=
  ∀ j, symmetricWord D m j → ∃ k, symmetricWord D m k ∧
    (∫ z, residual B x 0 m j k z ∂directions D) ≤ 0

def pulled (B : (D → ℂ) → ℝ) (x : D → ℂ) (t : ℝ) (z : D → ℂ) : ℝ :=
  B (shifted (axial x t) z)

end SphereMoments
#print axioms SphereMoments.residual
#print axioms SphereMoments.residualAt
#print axioms SphereMoments.StaticBound
#print axioms SphereMoments.pulled
