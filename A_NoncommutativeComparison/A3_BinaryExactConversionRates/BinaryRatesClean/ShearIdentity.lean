import LineMinimum
import ShearValue
import MixedSmooth

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D]

variable {B g : (D → ℂ) → ℝ} {x y : D → ℂ}

theorem shear_identity (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (h : FramePair x y) (a : ℂ) (n : ℕ) :
    (∫ z, shearValue B x y n a z ∂directions D) =
    ∫ z, axisCoord x z ^ n * profile (n + Fintype.card D) (Real.log (B z))
      (massSq (shear x y (-a) z)) ∂directions D := by
  let F := fun z => shearValue B x y n a z * massSq (shear x y a z) ^ Fintype.card D
  have c : ∀ z, z ≠ 0 → ContinuousAt F z := by
    intro z e
    have J : ContinuousAt (shearValue B x y n a) z :=
      (value_cont b p s h n a e).comp (x := z) (f := fun z => (a,z)) (by fun_prop)
    have L : Continuous (fun z => massSq (shear x y a z)) := by
      unfold massSq shear dotProduct
      fun_prop
    exact J.mul (L.pow _).continuousAt
  have j := shear_change h (-a) c
  rw [neg_neg] at j
  refine Eq.trans ?_ (j.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [directions_unit D] with z u
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ (mass_pos (shear_ne h a (unit_ne u))).ne')).symm
  · apply integral_congr_ae
    filter_upwards [directions_unit D] with z u
    unfold F
    rw [shear_inverse_mass h a u,inv_pow,← div_eq_mul_inv,shear_reduce s p h a n u]

theorem mix_identity (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (h : FramePair x y) (c : Continuous g)
    (l : ∀ z, star z ⬝ᵥ z = 1 → g z = Real.log (B z)) (n : ℕ) (r : ℝ) :
    (∫ u, shearFamily B x y n r u ∂mixMeasure D) = ∫ u, pack x y n g r u ∂mixMeasure D := by
  let _ := directions_prob D
  let _ := directions_prob Unit
  have i : Integrable (pack x y n g r) (mixMeasure D) := by
    refine mix_int fun w z hw hz => ?_
    exact (pack_cont c h n r w z hw hz).comp (x := (w,z)) (f := fun u => (r,u)) (by fun_prop)
  rw [mixMeasure,integral_prod _ (family_int b p s h n r),integral_prod _ i]
  apply integral_congr_ae
  filter_upwards [directions_unit Unit] with w hw
  change (∫ z, shearValue B x y n ((r:ℂ)*w ()) z ∂directions D) = _
  rw [shear_identity b p s h]
  apply integral_congr_ae
  filter_upwards [directions_unit D] with z u
  rw [shear_den h hw u,← l z u]
  rfl

end SphereCalculus
#print axioms SphereCalculus.shear_identity
#print axioms SphereCalculus.mix_identity
