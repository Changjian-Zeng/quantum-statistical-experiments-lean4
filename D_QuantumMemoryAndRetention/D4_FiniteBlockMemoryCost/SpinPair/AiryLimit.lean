import AiryGaussian

noncomputable section
namespace AiryTail
open Real Filter Topology Asymptotics

def factor (x : ℝ) := exp (-(2*x*√x)/3)

def representation (A : ℝ → ℝ) : Prop :=
  ∀ᶠ x in atTop, A x = factor x / (2*π) * oscillatory x

def leading (x : ℝ) := factor x / (2*√π*scale x)

variable {A : ℝ → ℝ}

theorem factor_pos (x : ℝ) : 0 < factor x := exp_pos _

theorem factor_le {x : ℝ} (h : 0 ≤ x) : factor x ≤ 1 := by
  rw [factor,exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)

theorem eventually_positive (h : representation A) : ∀ᶠ x in atTop, 0 < A x := by
  filter_upwards [h,oscillatory_pos] with x e p
  rw [e]
  exact mul_pos (div_pos (factor_pos x) (by positivity)) p

theorem vanishing (h : representation A) : Tendsto A atTop (𝓝 0) := by
  have hi : Tendsto (fun x => 1 / (2*π) * oscillatory x) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 1 / (2*π))).mul oscillatory_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    ((eventually_positive h).mono (fun _ p => p.le)) ?_
  filter_upwards [h,oscillatory_pos,eventually_ge_atTop (0:ℝ)] with x e p hx
  rw [e]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (factor_le hx) (by positivity)) p.le

theorem quotient {x : ℝ} (hx : 0 < x) :
    (factor x / (2*π) * oscillatory x) / leading x = normalized x / √π := by
  have s := scale_pos hx
  have a := factor_pos x
  have t := Real.sqrt_pos.mpr pi_pos
  have b := Real.sq_sqrt pi_pos.le
  rw [leading,oscillatory_eq hx]
  field_simp
  ring_nf
  rw [b]

theorem tail_equivalent (h : representation A) : IsEquivalent atTop A leading := by
  apply isEquivalent_of_tendsto_one
  have p := (Real.sqrt_pos.mpr pi_pos).ne'
  have eq : Tendsto (fun x => normalized x / √π) atTop (𝓝 1) := by
    simpa only [div_self p] using normalized_limit.div_const (√π)
  apply eq.congr'
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with x e hx
  rw [Pi.div_apply,e,quotient hx]

end AiryTail
