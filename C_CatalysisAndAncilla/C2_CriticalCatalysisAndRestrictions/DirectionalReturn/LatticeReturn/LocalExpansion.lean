import LatticeReturn.Core

noncomputable section
namespace LatticeReturn
open Filter Topology
open scoped ComplexConjugate

def expSecond (z : ℂ) := dslope (dslope Complex.exp 0) 0 z

theorem expSecond_continuous : Continuous expSecond :=
  continuous_iff_continuousAt.mpr fun _ =>
    ((analyticAt_cexp.dslope 0).dslope 0).continuousAt

theorem expSecond_zero : expSecond 0 = 1 / 2 := by
  let f := dslope Complex.exp 0
  have ha (z) : AnalyticAt ℂ f z := analyticAt_cexp.dslope 0
  have hf (z) : HasDerivAt f (deriv f z) z := (ha z).differentiableAt.hasDerivAt
  have eq : ((fun z => z) * f) = (fun z => Complex.exp z - 1) := by
    funext z
    simpa only [Pi.mul_apply,f,sub_zero,smul_eq_mul,Complex.exp_zero] using sub_smul_dslope Complex.exp 0 z
  have eq' : (fun z => f z + z * deriv f z) = Complex.exp := by
    funext z
    have h := (hasDerivAt_id' z).mul (hf z)
    rw [eq,one_mul] at h
    exact h.unique ((Complex.hasDerivAt_exp z).sub_const 1)
  have hd := (hf 0).add ((hasDerivAt_id' (0:ℂ)).mul
    (ha 0).deriv.differentiableAt.hasDerivAt)
  have he : (f + (fun z => z) * deriv f) = Complex.exp := eq'
  rw [he,zero_mul,one_mul,add_zero] at hd
  have h2 := hd.unique (Complex.hasDerivAt_exp 0)
  rw [Complex.exp_zero] at h2
  unfold expSecond
  rw [dslope_same]
  change deriv f 0 = 1 / 2
  linear_combination h2 / 2

theorem exp_second_order (z : ℂ) : Complex.exp z = 1 + z + z^2 * expSecond z := by
  have h0 := sub_smul_dslope Complex.exp 0 z
  have h1 := sub_smul_dslope (dslope Complex.exp 0) 0 z
  rw [sub_zero,smul_eq_mul,Complex.exp_zero] at h0
  rw [sub_zero,smul_eq_mul,dslope_same,(Complex.hasDerivAt_exp 0).deriv,
    Complex.exp_zero] at h1
  unfold expSecond
  linear_combination -h0 - z * h1

theorem local_power_exp {N : ℕ → ℕ} {u : ℕ → ℂ} {a : ℂ}
    (hu : Tendsto u atTop (𝓝 1))
    (hs : Tendsto (fun n => (N n : ℂ) * (u n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n => u n ^ N n) atTop (𝓝 (Complex.exp a)) := by
  have hlog : Tendsto (fun n => dslope Complex.log 1 (u n)) atTop (𝓝 1) := by
    have hf := ((analyticAt_clog Complex.one_mem_slitPlane).dslope 1).continuousAt.tendsto.comp hu
    simpa only [dslope_same,(Complex.hasDerivAt_log Complex.one_mem_slitPlane).deriv,
      inv_one,Function.comp_def] using hf
  have hprod : Tendsto (fun n => (N n : ℂ) * Complex.log (u n)) atTop (𝓝 a) := by
    have h := hs.mul hlog
    rw [mul_one] at h
    exact h.congr (fun n => by
      have he := sub_smul_dslope Complex.log 1 (u n)
      rw [smul_eq_mul,Complex.log_one,sub_zero] at he
      rw [mul_assoc,he])
  apply (Complex.continuous_exp.continuousAt.tendsto.comp hprod).congr'
  filter_upwards [hu.eventually (isOpen_ne.mem_nhds one_ne_zero)] with n hn
  exact (Complex.exp_nat_mul _ _).trans (by rw [Complex.exp_log hn])

end LatticeReturn
