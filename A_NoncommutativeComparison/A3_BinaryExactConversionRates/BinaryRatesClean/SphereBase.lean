import SplitConclusion
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
namespace SphereMoments
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

abbrev Space (D : Type) := EuclideanSpace ℂ D

abbrev Shell (D : Type) [Fintype D] := Metric.sphere (0 : Space D) 1

def shellVec (v : Shell D) : D → ℂ := v.val.ofLp

def baseVol (D : Type) [Fintype D] : Measure (Space D) :=
  (volume : Measure (D → ℂ)).map (WithLp.linearEquiv 2 ℝ (D → ℂ)).symm

theorem base_haar (D : Type) [Fintype D] : (baseVol D).IsAddHaarMeasure :=
  Measure.MapLinearEquiv.isAddHaarMeasure _ _

attribute [local instance] base_haar

def shellArea (D : Type) [Fintype D] := (baseVol D).toSphere

def areaMass (D : Type) [Fintype D] := shellArea D univ

def directions (D : Type) [Fintype D] : Measure (D → ℂ) :=
  (areaMass D)⁻¹ • (shellArea D).map shellVec

theorem shell_finite (D : Type) [Fintype D] : IsFiniteMeasure (shellArea D) := by
  unfold shellArea
  infer_instance

theorem area_ne_top (D : Type) [Fintype D] : areaMass D ≠ ∞ := by
  let _ := shell_finite D
  exact measure_ne_top _ _

theorem area_ne_zero (D : Type) [Fintype D] [Nonempty D] : areaMass D ≠ 0 :=
  Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero (baseVol D))

theorem shell_continuous : Continuous (shellVec (D := D)) :=
  (PiLp.continuous_ofLp 2 (fun _ : D => ℂ)).comp continuous_subtype_val

theorem shell_one (v : Shell D) : star (shellVec v) ⬝ᵥ shellVec v = 1 := by
  have h : ‖v.val‖ = 1 := by simp
  unfold shellVec
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, h, RCLike.ofReal_one, one_pow]

theorem directions_prob (D : Type) [Fintype D] [Nonempty D] :
    IsProbabilityMeasure (directions D) := by
  constructor
  rw [directions, smul_apply, Measure.map_apply shell_continuous.measurable
    MeasurableSet.univ, preimage_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (area_ne_zero D) (area_ne_top D)

theorem directions_unit (D : Type) [Fintype D] :
    ∀ᵐ z ∂directions D, star z ⬝ᵥ z = 1 := by
  have s : MeasurableSet {z : D → ℂ | ¬ star z ⬝ᵥ z = 1} :=
    (isClosed_eq (continuous_id.star.dotProduct continuous_id) continuous_const).measurableSet.compl
  rw [ae_iff,directions,smul_apply,Measure.map_apply shell_continuous.measurable s]
  simp [Set.preimage, shell_one]

end SphereMoments
#print axioms SphereMoments.Space
#print axioms SphereMoments.Shell
#print axioms SphereMoments.shellVec
#print axioms SphereMoments.baseVol
#print axioms SphereMoments.base_haar
#print axioms SphereMoments.shellArea
#print axioms SphereMoments.areaMass
#print axioms SphereMoments.directions
#print axioms SphereMoments.shell_finite
#print axioms SphereMoments.area_ne_top
#print axioms SphereMoments.area_ne_zero
#print axioms SphereMoments.shell_continuous
#print axioms SphereMoments.shell_one
#print axioms SphereMoments.directions_prob
#print axioms SphereMoments.directions_unit
