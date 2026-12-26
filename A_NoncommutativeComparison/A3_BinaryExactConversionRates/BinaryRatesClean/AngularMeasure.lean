import GaussianFrame
import GaussianShift
import ShellMeasure

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D]

theorem angular_measure (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    AngularLaw (directions D) where
  unit := directions_unit D
  integrable := fun _ _ a b => word_pair_integrable a b
  frame := fun _ _ a b => gaussian_frame a b
  change := by
    intro A h f mf fi
    have g := directions_iff (D := D)
      (mf.comp (direction_measurable A)).stronglyMeasurable
    obtain ⟨i,e⟩ := gaussian_shift h f (g.mp fi)
    exact shell_change mf i e

theorem sphere_measure (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    SphereLaw (directions D) := sphere_of_angular (angular_measure D)

end SphereMoments
#print axioms SphereMoments.angular_measure
#print axioms SphereMoments.sphere_measure
