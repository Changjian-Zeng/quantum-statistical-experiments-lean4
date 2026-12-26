import QuantumCommon.PhaseLocal
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace QuantumCommon
open Real

def phaseWidth (V : ℝ) : ℝ := 4 * π / √V

theorem phase_width_le {V : ℝ} : 1 / √V ≤ phaseWidth V := by
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith [pi_gt_three]

theorem phase_local_real {c s r t : ℝ} {h j i : ℕ}
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) (hi : phaseDrift c s r h j = i)
    (hw : phaseWidth (phaseCurvature c s r h j) ≤ 1)
    (he : phaseRemainder c s r h j * phaseWidth (phaseCurvature c s r h j)^3 ≤ 1/4)
    (ht : |t| ≤ phaseWidth (phaseCurvature c s r h j)) :
    phaseHeight c s r h j / 2 ≤
      (phaseProduct c s r h j i t).re * exp (phaseCurvature c s r h j * t^2/2) := by
  have herr := phase_local_error ha hb hi (ht.trans hw)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 3)
    (by unfold phaseRemainder phaseCubic; positivity : 0 ≤ phaseRemainder c s r h j)
  have hx := (exp_le_exp.mpr (hm.trans he)).trans
    (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  have hu := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans herr)
  rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hu
  have hH : 0 < phaseHeight c s r h j := by unfold phaseHeight; positivity
  linarith only [hu, hH, mul_le_mul_of_nonneg_left hx hH.le]

theorem phase_core_real {c s r t : ℝ} {h j i : ℕ}
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) (hi : phaseDrift c s r h j = i)
    (hv : 0 < phaseCurvature c s r h j)
    (hw : phaseWidth (phaseCurvature c s r h j) ≤ 1)
    (he : phaseRemainder c s r h j * phaseWidth (phaseCurvature c s r h j)^3 ≤ 1/4)
    (ht : |t| ≤ 1 / √(phaseCurvature c s r h j)) :
    phaseHeight c s r h j / 4 ≤ (phaseProduct c s r h j i t).re := by
  have hh := phase_local_real ha hb hi hw he (ht.trans (phase_width_le))
  have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs, div_pow, Real.sq_sqrt hv.le, one_pow, le_div_iff₀ hv] at ht'
  have hx := (exp_le_exp.mpr (by linarith only [ht'] :
    phaseCurvature c s r h j * t^2/2 ≤ 1/2)).trans
    (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hH : 0 < phaseHeight c s r h j := by unfold phaseHeight; positivity
  have hf := pos_of_mul_pos_left ((half_pos hH).trans_le hh) (exp_pos _).le
  linarith only [hh, mul_le_mul_of_nonneg_left hx hf.le]

end QuantumCommon
