import SphereBase

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [Nonempty D]

theorem area_positive (D : Type) [Fintype D] [Nonempty D] : 0 < (areaMass D).toReal :=
  ENNReal.toReal_pos (area_ne_zero D) (area_ne_top D)

omit [NormedSpace ℝ G] in
theorem directions_iff {f : (D → ℂ) → G} (m : StronglyMeasurable f) :
    Integrable f (directions D) ↔ Integrable (fun z => f (shellVec z)) (shellArea D) := by
  have hn := ENNReal.inv_ne_zero.mpr (area_ne_top D)
  have ht := ENNReal.inv_ne_top.mpr (area_ne_zero D)
  have e : AEStronglyMeasurable f ((shellArea D).map shellVec) :=
    m.aestronglyMeasurable
  rw [directions,integrable_smul_measure hn ht]
  exact integrable_map_measure e shell_continuous.measurable.aemeasurable

omit [Nonempty D] in
theorem directions_eval {f : (D → ℂ) → G} (m : StronglyMeasurable f) :
    (∫ z, f z ∂directions D) =
      (areaMass D).toReal⁻¹ • ∫ v, f (shellVec v) ∂shellArea D := by
  have e : AEStronglyMeasurable f ((shellArea D).map shellVec) :=
    m.aestronglyMeasurable
  rw [directions,integral_smul_measure,ENNReal.toReal_inv,
    integral_map shell_continuous.measurable.aemeasurable e]

end SphereMoments
#print axioms SphereMoments.area_positive
#print axioms SphereMoments.directions_iff
#print axioms SphereMoments.directions_eval
