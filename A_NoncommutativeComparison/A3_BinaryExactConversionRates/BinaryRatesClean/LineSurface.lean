import ShearIdentity
import OriginMoment
import SecondSign
import ShiftSurface
import MixedSmooth
import LineMinimum

noncomputable section
namespace SphereCalculus
open Matrix QCert JointGrid CongruentForms ExteriorPowers CircleLimits SphereMoments
open MeasureTheory Filter Topology Set Metric WithLp
open scoped MatrixOrder ComplexOrder ENNReal NNReal BigOperators
set_option maxHeartbeats 1800000

variable {D : Type} [Fintype D]

variable [DecidableEq D] [Nonempty D]

variable {B g : (D → ℂ) → ℝ} {x y : D → ℂ}

theorem shear_lower (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (l : LineMean B) (c : Continuous g)
    (k : ∀ z, star z ⬝ᵥ z = 1 → g z = Real.log (B z))
    (h : FramePair x y) (n : ℕ) : -1 ≤ shiftAt g x y (n+1) := by
  have min (r : ℝ) := family_minimum b p s h l n r
  simp_rw [mix_identity b p s h c k] at min
  have q := second_sign min (pack_deriv c h n) (pack_second c h n 0)
  have i : Integrable (packTwo x y n g 0) (mixMeasure D) := by
    refine mix_int fun w z hw hz => ?_
    exact (two_cont c h n 0 w z hw hz).comp (x := (w,z)) (f := fun u => ((0:ℝ),u)) (by fun_prop)
  have r := mul_nonneg (scale_nonneg D (n+1)) q
  rw [origin_moment h c n i] at r
  have a : 0 < (Fintype.card D:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith only [nonneg_of_mul_nonneg_right r (by positivity : (0:ℝ)<2*((n:ℝ)+Fintype.card D))]

theorem surface_of_line (b : Continuous B) (p : ∀ z, star z ⬝ᵥ z = 1 → 0 < B z)
    (s : QuadraticScale B) (a : Invariant B) (l : LineMean B) (x : D → ℂ) (m : ℕ) :
    SurfaceApprox B x m := by
  obtain ⟨g,c,_,k⟩ := log_extend b p a
  apply surface_of_shift b p a _ x m
  apply shift_congr k
  have v : ∀ᶠ n : ℕ in atTop, ∀ x y, FramePair x y → -1 ≤ shiftAt g x y n := by
    filter_upwards [eventually_gt_atTop 0] with n hn x y h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact shear_lower b p s l c k h j
  exact v.frequently

end SphereCalculus
#print axioms SphereCalculus.shear_lower
#print axioms SphereCalculus.surface_of_line
