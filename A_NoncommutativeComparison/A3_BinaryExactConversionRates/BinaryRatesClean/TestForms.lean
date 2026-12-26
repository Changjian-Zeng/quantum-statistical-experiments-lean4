import PolynomialRange
import DriftVector
import EnergyPair

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D]
variable {E : Type} [AddCommGroup E] [Module ℝ E]

structure TestForms (B : (D → ℂ) → ℝ) (x : D → ℂ) (m : ℕ)
    (F T : E →ₗ[ℝ] FieldSpace D) (V : ℕ → Submodule ℝ (FieldSpace D))
    (v : E → C(D → ℂ, D → ℂ)) (k : E → (Fin m → D) → ℂ) : Prop where
  filtered : FilteredRange B m F T V
  target : ∀ j, symmetricWord D m j → driftEval x m j ∈ V 1
  sym : ∀ z, symmetricWord D m (k z)
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, mass B m (T z) ≤ C * energy B m (v z)
  split : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ z,
    let A := fun w => (B w) ^ t
    let h := (F + t • T) z - wordEval m (k z)
    pairing A m h (wordEval m (k z)) = 0 ∧
      (Fintype.card D : ℝ) * energy A m (v z) ≤ mass A m h
  dual : ∀ z j, symmetricWord D m j →
    pairing B m ((F + T) z - wordEval m (k z)) (driftEval x m j) =
      dualEnergy B m (v z) (slopeVector x m j)

end SphereMoments
#print axioms SphereMoments.TestForms
