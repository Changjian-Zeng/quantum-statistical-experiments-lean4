import FlagOverlap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace AuxiliaryRadius
open Real Set
set_option maxHeartbeats 900000

theorem sinh_control {t : ℝ} (ht : 0 ≤ t) : sinh t ≤ t*cosh t := by
  let F := fun x : ℝ => x*cosh x-sinh x
  have a (x : ℝ) : HasDerivAt F (x*sinh x) x := by
    convert! ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
    ring
  have m : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (a x).continuousAt.continuousWithinAt)
      (fun x _ => (a x).differentiableAt.differentiableWithinAt)
    intro x hx
    have u : 0 ≤ x := interior_subset hx
    rw [(a x).deriv]
    exact mul_nonneg u (sinh_nonneg_iff.mpr u)
  have f := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simpa [F] using f

theorem log_cosh_quadratic :
    AntitoneOn (fun x : ℝ => log (cosh x)-x^2/2) (Ici 0) := by
  have a (x : ℝ) : HasDerivAt (fun t : ℝ => log (cosh t)-t^2/2)
      (sinh x/cosh x-x) x := by
    convert! ((hasDerivAt_cosh x).log (cosh_pos x).ne').sub
      (((hasDerivAt_id' x).pow 2).div_const 2) using 1
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x _ => (a x).continuousAt.continuousWithinAt)
    (fun x _ => (a x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(a x).deriv,sub_nonpos,div_le_iff₀ (cosh_pos x)]
  exact sinh_control (interior_subset hx)

theorem cosh_bound {u v A : ℝ} (hu : 0 < u) (hv : u < v) (ha : 0 ≤ A)
    (size : A^2 ≤ u*v/(u+v)) (x : ℝ) :
    log (cosh (x*A/u)) - log (cosh (x*A/v)) ≤ (1/u-1/v)*x^2/2 := by
  have h := hu.trans hv
  have o : |x*A/v| ≤ |x*A/u| := by
    rw [abs_div,abs_div,abs_of_pos h,abs_of_pos hu,abs_mul,abs_of_nonneg ha]
    exact div_le_div_of_nonneg_left (by positivity) hu hv.le
  have f := log_cosh_quadratic (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) o
  simp only [cosh_abs,sq_abs] at f
  have t : A^2*(u+v)/(u*v) ≤ 1 := (div_le_one (mul_pos hu h)).mpr
    ((le_div_iff₀ (add_pos hu h)).mp size)
  have d := sub_nonneg.mpr (one_div_le_one_div_of_le hu hv.le)
  have bound : (x*A/u)^2 - (x*A/v)^2 ≤ (1/u-1/v)*x^2 := by
    calc
      _ = ((1/u-1/v)*x^2)*(A^2*(u+v)/(u*v)) := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg d (sq_nonneg _)) t
  linarith only [f,bound]

end AuxiliaryRadius

