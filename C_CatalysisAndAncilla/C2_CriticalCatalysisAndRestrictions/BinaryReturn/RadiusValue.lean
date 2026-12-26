import RadiusCosh
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace AuxiliaryRadius
open MeasureTheory Real Set
open scoped ENNReal
set_option maxHeartbeats 1600000

def curve (u x : ℝ) := exp (-(log u)/2-x^2/(2*u))
def exponent (u v A : ℝ) := (log v-log u)/2 - (1/u-1/v)*A^2/2
def blend (μ : Measure ℝ) (u x : ℝ) := ∫ t, curve u (x-t) ∂μ
def Admits (u v A B : ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ, |t| ≤ A) ∧
    ∀ x, blend μ u x ≤ B * blend μ v x

variable {u v A B : ℝ}

theorem curve_integrable (hu : 0 < u) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun t => curve u (x-t)) μ := by
  refine (integrable_const (exp (-(log u)/2))).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (show Continuous (fun t => curve u (x-t)) by unfold curve; fun_prop).aestronglyMeasurable
  rw [Real.norm_eq_abs,curve,abs_of_pos (exp_pos _),exp_le_exp]
  exact sub_le_self _ (by positivity)

theorem center_lower (hu : 0 < u) (hv : u < v) (h : Admits u v A B) :
    exp (exponent u v A) ≤ B := by
  obtain ⟨μ,hμ,ha,hb⟩ := h
  have vp := hu.trans hv
  have g : 0 < blend μ v 0 := by
    rw [blend,show (fun t => curve v (0-t)) = (fun t => exp (-(log v)/2-(0-t)^2/(2*v))) from rfl,integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le)
      (curve_integrable vp μ 0)]
    simp [Function.support,exp_ne_zero]
  apply le_of_mul_le_mul_right _ g
  apply le_trans _ (hb 0)
  rw [blend,← integral_const_mul,blend]
  apply integral_mono_ae ((curve_integrable vp μ 0).const_mul _) (curve_integrable hu μ 0)
  filter_upwards [ha] with t ht
  have a : t^2 ≤ A^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [curve,curve,← exp_add,exp_le_exp,exponent]
  have d := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (one_div_le_one_div_of_le hu hv.le))
  linear_combination d / 2

theorem twin (u A x : ℝ) :
    curve u (x-A)+curve u (x-(-A)) =
      exp (-(log u)/2-(x^2+A^2)/(2*u)) * (2*cosh (x*A/u)) := by
  rw [cosh_eq,show 2*((exp (x*A/u)+exp (-(x*A/u)))/2) =
    exp (x*A/u)+exp (-(x*A/u)) by ring,mul_add,← exp_add,← exp_add,curve,curve]
  congr 2 <;> ring

theorem twin_upper (hu : 0 < u) (hv : u < v) (ha : 0 ≤ A)
    (size : A^2 ≤ u*v/(u+v)) (x : ℝ) :
    curve u (x-A)+curve u (x-(-A)) ≤
      exp (exponent u v A) * (curve v (x-A)+curve v (x-(-A))) := by
  rw [twin,twin,← log_le_log_iff (mul_pos (exp_pos _) (mul_pos (by norm_num) (cosh_pos _)))
    (mul_pos (exp_pos _) (mul_pos (exp_pos _) (mul_pos (by norm_num) (cosh_pos _))))]
  simp only [log_mul (exp_pos _).ne' (mul_pos (by norm_num : (0:ℝ) < 2) (cosh_pos _)).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (cosh_pos _).ne',log_exp]
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp,
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_mul (by norm_num) (cosh_pos _).ne']
  unfold exponent
  linear_combination cosh_bound hu hv ha size x

def symmetric (A : ℝ) : Measure ℝ :=
  ((2:ℝ≥0∞)⁻¹) • (Measure.dirac A + Measure.dirac (-A))

theorem symmetric_mass (A : ℝ) : IsProbabilityMeasure (symmetric A) := by
  constructor
  simp [symmetric]
  rw [← mul_two,ENNReal.inv_mul_cancel (by norm_num) (by simp)]

theorem symmetric_range (ha : 0 ≤ A) : ∀ᵐ t ∂symmetric A, |t| ≤ A := by
  unfold symmetric
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  simp [abs_of_nonneg ha]

theorem symmetric_blend (hu : 0 < u) (A x : ℝ) :
    blend (symmetric A) u x = (curve u (x-A)+curve u (x-(-A)))/2 := by
  rw [blend,symmetric,integral_smul_measure,integral_add_measure
    (curve_integrable hu _ x) (curve_integrable hu _ x),integral_dirac,integral_dirac]
  simp
  ring

theorem radius_iff (hu : 0 < u) (hv : u < v) (ha : 0 ≤ A) (size : A^2 ≤ u*v/(u+v)) :
    Admits u v A B ↔ exp (exponent u v A) ≤ B := by
  refine ⟨center_lower hu hv,fun h => ⟨symmetric A,symmetric_mass A,symmetric_range ha,?_⟩⟩
  intro x
  rw [symmetric_blend hu,symmetric_blend (hu.trans hv),← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((twin_upper hu hv ha size x).trans
    (mul_le_mul_of_nonneg_right h (add_nonneg (exp_pos _).le (exp_pos _).le))) (by norm_num)

end AuxiliaryRadius
