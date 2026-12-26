import QuantumCommon.PhaseCore
import QuantumCommon.PhaseGaussian

noncomputable section
namespace QuantumCommon
open Real MeasureTheory

def phaseTail (H V t : ℝ) : ℝ := H/64 * exp (-(V / π^2)*t^2)

private theorem phase_tail_exp {V t : ℝ} (hv : 0 < V)
    (ht : |t| ≤ π) (hw : phaseWidth V ≤ |t|) :
    exp (-V * (1 - cos t)) ≤ (1/64) * exp (-(V / π^2) * t^2) := by
  have ht' := pow_le_pow_left₀ (by unfold phaseWidth; positivity) hw 2
  rw [phaseWidth, div_pow, Real.sq_sqrt hv.le, sq_abs, div_le_iff₀ hv] at ht'
  have hd : 16 ≤ V / π^2 * t^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [ht']
  have he : exp (-16) ≤ 1/64 := by
    rw [exp_neg, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    have h := pow_le_pow_left₀ (by norm_num) (add_one_le_exp 8) 2
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  have hx := mul_le_mul_of_nonneg_left (cos_le_one_sub_mul_cos_sq ht) hv.le
  simp only [div_eq_mul_inv] at hx hd ⊢
  linarith only [hd, hx]

theorem phase_tail_real {c s r t : ℝ} {h j i : ℕ}
    (ha : 0 < c+s*r) (hb : 0 < s-c*r) (hi : phaseDrift c s r h j = i)
    (hv : 0 < phaseCurvature c s r h j)
    (hw : phaseWidth (phaseCurvature c s r h j) ≤ 1)
    (he : phaseRemainder c s r h j * phaseWidth (phaseCurvature c s r h j)^3 ≤ 1/4)
    (ht : |t| ≤ π) :
    0 ≤ (phaseProduct c s r h j i t).re +
      phaseTail (phaseHeight c s r h j) (phaseCurvature c s r h j) t := by
  have hH : 0 < phaseHeight c s r h j := by unfold phaseHeight; positivity
  rcases le_total |t| (phaseWidth (phaseCurvature c s r h j)) with ht' | ht'
  · have hf := phase_local_real ha hb hi hw he ht'
    exact add_nonneg (pos_of_mul_pos_left ((half_pos hH).trans_le hf) (exp_pos _).le).le
      (by unfold phaseTail; positivity)
  · have hf := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      (phase_modulus h j i ha hb t))
    unfold phaseTail
    linarith only [hf, mul_le_mul_of_nonneg_left (phase_tail_exp hv ht ht') hH.le]

theorem phase_tail_integral {H V : ℝ} (hH : 0 ≤ H) (hv : 0 < V) :
    (∫ t in -π..π, phaseTail H V t) ≤ H/8 * (1 / √V) := by
  have hi := integrable_exp_neg_mul_sq (by positivity : 0 < V / π^2)
  unfold phaseTail
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  refine (mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
    (ae_of_all _ (fun t => (exp_pos _).le))) (by positivity : 0 ≤ H/64)).trans ?_
  rw [integral_gaussian, div_div_eq_mul_div, Real.sqrt_div (by positivity),
    Real.sqrt_mul pi_pos.le, Real.sqrt_sq pi_pos.le]
  have hp : √π * π ≤ 8 := by
    have hs : √π ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [pi_lt_four]⟩
    exact (mul_le_mul hs pi_lt_four.le pi_pos.le (by norm_num)).trans (by norm_num)
  calc
    _ ≤ H / 64 * (8 / √V) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

end QuantumCommon
