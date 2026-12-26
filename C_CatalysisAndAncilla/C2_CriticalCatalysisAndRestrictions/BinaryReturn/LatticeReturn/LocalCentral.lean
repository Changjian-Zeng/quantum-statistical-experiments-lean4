import LatticeReturn.LocalExpansion
import LatticeReturn.LocalDecay

noncomputable section
namespace LatticeReturn.Step
open Real Filter Set Topology
variable (E : Step)
set_option maxHeartbeats 300000

def centered (t z : ℝ) := osc (-E.mu t) z * E.char t z

def correction (t z : ℝ) :=
  ∑ i, ((E.prob t i * ((E.l i:ℝ) - E.mu t)^2 : ℝ):ℂ) *
    expSecond (Complex.I * (((E.l i:ℝ) - E.mu t : ℝ):ℂ) * (z:ℂ))

theorem correction_zero (t : ℝ) :
    E.correction t 0 = ((E.variance t / 2 : ℝ):ℂ) := by
  simp only [correction,Complex.ofReal_zero,mul_zero,expSecond_zero,← Finset.sum_div,
    ← Complex.ofReal_sum,variance,Complex.ofReal_div,Complex.ofReal_ofNat,mul_one_div]

theorem correction_cont : Continuous (fun p : ℝ × ℝ => E.correction p.1 p.2) := by
  unfold correction
  apply continuous_finsetSum
  intro i _
  have hm := E.mu_cont.comp (continuous_fst (Y := ℝ))
  have hp := (E.prob_continuous i).comp (continuous_fst (Y := ℝ))
  have h := expSecond_continuous
  unfold Function.comp at hm hp
  fun_prop

private theorem osc_correction (p x z : ℝ) :
    (p:ℂ)*osc x z = (p:ℂ) + Complex.I * (z:ℂ) * ((p*x:ℝ):ℂ) -
      (z:ℂ)^2 * (((p*x^2:ℝ):ℂ) * expSecond (Complex.I * (x:ℂ) * (z:ℂ))) := by
  rw [osc,exp_second_order,mul_pow,mul_pow,Complex.I_sq]
  push_cast
  ring

theorem centered_expand (t z : ℝ) :
    E.centered t z - 1 = -(z:ℂ)^2 * E.correction t z := by
  have hsum : (∑ i, E.prob t i * ((E.l i:ℝ) - E.mu t)) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,E.prob_sum,one_mul]
    exact sub_self (E.mu t)
  have hf (i) : osc (-E.mu t) z * ((E.prob t i:ℂ) * osc (E.l i) z) =
      (E.prob t i:ℂ)*osc ((E.l i:ℝ)-E.mu t) z := by
    rw [mul_left_comm,osc_mul,sub_eq_neg_add]
  rw [centered,char,Finset.mul_sum]
  simp only [hf]
  simp only [osc_correction,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Complex.ofReal_sum,hsum,E.prob_sum,Complex.ofReal_one,
    Complex.ofReal_zero,mul_zero,add_zero,correction]
  ring

theorem centered_limit {N : ℕ → ℕ} {t : ℕ → ℝ} {s : ℝ}
    (hN : Tendsto N atTop atTop) (ht : Tendsto t atTop (𝓝 s)) (y : ℝ) :
    Tendsto (fun n => E.centered (t n) (y / √(N n:ℝ)) ^ N n) atTop
      (𝓝 (Complex.exp (-((E.variance s / 2 : ℝ):ℂ) * (y:ℂ)^2))) := by
  let z := fun n => y / √(N n:ℝ)
  have hz : Tendsto z atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))
  have hc : Tendsto (fun n => E.correction (t n) (z n)) atTop
      (𝓝 ((E.variance s / 2 : ℝ):ℂ)) := by
    rw [← E.correction_zero]
    have hh := (E.correction_cont.tendsto (s,0)).comp (ht.prodMk_nhds hz)
    simpa only [Function.comp_def] using hh
  have hz' : Tendsto (fun n => (z n:ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp hz
  apply local_power_exp
  · have h := ((hz'.pow 2).neg.mul hc).add_const (1:ℂ)
    simp only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_mul,zero_add] at h
    exact h.congr (fun n => (sub_eq_iff_eq_add.mp (E.centered_expand (t n) (z n))).symm)
  · have h := hc.neg.mul_const ((y:ℂ)^2)
    apply h.congr'
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    have he : (N n:ℂ) * (z n:ℂ)^2 = (y:ℂ)^2 := by
      have hr : (N n:ℝ) * (z n)^2 = y^2 := by
        unfold z
        rw [div_pow,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
      exact_mod_cast hr
    change -(E.correction (t n) (z n)) * (y:ℂ)^2 =
      (N n:ℂ) * (E.centered (t n) (z n) - 1)
    rw [E.centered_expand,← he]
    ring

end LatticeReturn.Step
