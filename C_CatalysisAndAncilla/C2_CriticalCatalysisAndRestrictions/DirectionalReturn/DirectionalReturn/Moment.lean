import SpectralReturn

noncomputable section
namespace DirectionalReturn
open Real SpectralReturn MeasureTheory Set Filter
set_option maxHeartbeats 1200000

def momentKernel (s : ℝ) : ℝ := exp (s/4) * psi (-s)

theorem moment_kernel_pos (s : ℝ) : 0 < momentKernel s :=
  mul_pos (exp_pos _) (grid_psi_pos _)

theorem moment_kernel_integrable : Integrable momentKernel := by
  have hc : Continuous psi := by simpa only [zero_mul,zero_add] using grid_phase_continuous 0 0
  have hk : Continuous momentKernel := by unfold momentKernel; fun_prop
  have bound (s : ℝ) : ‖momentKernel s‖ ≤ exp (s/4 - |s|/2) := by
    rw [Real.norm_eq_abs,abs_of_pos (moment_kernel_pos s),momentKernel]
    have h := grid_psi_decay (-s)
    rw [abs_neg] at h
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
    rw [← exp_add,neg_div,sub_eq_add_neg]
  have lo : IntegrableOn momentKernel (Iic 0) := by
    have e := integrableOn_exp_mul_Iic (show (0:ℝ) < 1/4 by norm_num) 0
    exact Integrable.mono' e hk.aestronglyMeasurable (Eventually.of_forall fun s =>
      (bound s).trans (exp_le_exp.mpr (by linarith [abs_nonneg s])))
  have hi : IntegrableOn momentKernel (Ioi 0) := by
    have e := integrableOn_exp_mul_Ioi (show -(1:ℝ)/4 < 0 by norm_num) 0
    exact Integrable.mono' e hk.aestronglyMeasurable (Eventually.of_forall fun s =>
      (bound s).trans (exp_le_exp.mpr (by linarith [le_abs_self s])))
  simpa only [Iic_union_Ioi,integrableOn_univ] using lo.union hi

theorem moment_total_pos : 0 < ∫ s, momentKernel s := by
  rw [integral_pos_iff_support_of_nonneg (fun s => (moment_kernel_pos s).le)
    moment_kernel_integrable]
  have eq : Function.support momentKernel = univ :=
    eq_univ_of_forall (fun s => (moment_kernel_pos s).ne')
  simp [eq]

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def weighted (a b : Spec I) (s : ℝ) := exp (s/4) * eval a b (fun t => psi (t-s))

theorem weighted_sum (a b : Spec I) (s : ℝ) :
    weighted a b s = ∑ i, ∑ j, (wt a b i j * exp (posn a b i j / 4)) *
      momentKernel (s - posn a b i j) := by
  simp only [weighted,eval,Finset.mul_sum,momentKernel,neg_sub]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  conv_rhs =>
    rw [mul_assoc, ← mul_assoc (exp _), ← exp_add,
      show posn a b i j / 4 + (s - posn a b i j)/4 = s/4 by ring]
  ring

theorem weighted_integrable (a b : Spec I) : Integrable (weighted a b) := by
  rw [show weighted a b = _ from funext (weighted_sum a b)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (moment_kernel_integrable.comp_sub_right _).const_mul _

theorem weighted_integral (a b : Spec I) :
    (∫ s, weighted a b s) = eval a b (fun x => exp (x/4)) * ∫ s, momentKernel s := by
  have hs (i j : I) := (moment_kernel_integrable.comp_sub_right (posn a b i j)).const_mul
    (wt a b i j * exp (posn a b i j / 4))
  simp only [weighted_sum,eval,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hs i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hs i j)]
  simp only [integral_const_mul,integral_sub_right_eq_self]

theorem moment_mono (a b : Spec I) (c d : Spec O)
    (h : ∀ t : ℝ, 0 < t → harm a b t ≤ harm c d t) :
    eval a b (fun x => exp (x/4)) ≤ eval c d (fun x => exp (x/4)) := by
  apply le_of_mul_le_mul_right _ moment_total_pos
  rw [← weighted_integral, ← weighted_integral]
  apply integral_mono (weighted_integrable _ _) (weighted_integrable _ _)
  intro s
  have ht := h (exp s) (exp_pos _)
  rw [harmonic_eval,harmonic_eval] at ht
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ (exp_pos _)).mp ht) (exp_pos _).le

end DirectionalReturn
