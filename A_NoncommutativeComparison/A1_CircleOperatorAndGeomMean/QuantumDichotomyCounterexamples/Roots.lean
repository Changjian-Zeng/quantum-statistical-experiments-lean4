import Moment
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open Filter Real Matrix
open scoped Topology ComplexOrder
namespace QCert

/-- Moving eigenvalues need only be continuous. -/
theorem power_delta {a : ℝ → ℝ} (hc : ContinuousAt a 1) (hp : 0 < a 1) :
    HasDerivAt (fun t : ℝ => a t ^ t - a t) (a 1 * log (a 1)) 1 := by
  let w (t : ℝ) := log (a t) * (t-1)
  have hlog := hc.log hp.ne'
  have ht : Tendsto w (𝓝 1) (𝓝 0) := by
    have hw : ContinuousAt w 1 := hlog.mul (continuousAt_id.sub continuousAt_const)
    simpa [ContinuousAt,w] using hw
  have he : Tendsto (dslope exp 0) (𝓝 0) (𝓝 1) := by
    have hx := continuousAt_dslope_same.mpr (hasDerivAt_exp 0).differentiableAt
    simpa [ContinuousAt,dslope_same,(hasDerivAt_exp 0).deriv] using hx
  have hm := ((hc.tendsto.mul hlog.tendsto).mul (he.comp ht)).mono_left
    (nhdsWithin_le_nhds (s := {1}ᶜ))
  rw [mul_one] at hm
  rw [hasDerivAt_iff_tendsto_slope]
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin,(hc.eventually (lt_mem_nhds hp)).filter_mono
    nhdsWithin_le_nhds] with t ht1 hpt
  have ht' : t ≠ 1 := ht1
  have hpt' : 0 < a t := hpt
  change a t * log (a t) * dslope exp 0 (w t) =
    slope (fun t : ℝ => a t^t-a t) 1 t
  rw [slope_def_field,rpow_one,sub_self,sub_zero,eq_div_iff (sub_ne_zero.mpr ht')]
  have hw := sub_smul_dslope exp 0 (w t)
  rw [sub_zero,smul_eq_mul,exp_zero] at hw
  have hs : a t ^ t = a t * exp (w t) := by
    rw [rpow_def_of_pos hpt',show log (a t)*t = log (a t)+w t by unfold w; ring,
      exp_add,exp_log hpt']
  rw [hs]
  unfold w at *
  linarith only [congrArg (fun z : ℝ => a t * z) hw]

def upperRoot (s d : ℝ) := (s + √(s^2-4*d))/2
def lowerRoot (s d : ℝ) := (s - √(s^2-4*d))/2

theorem scalar_roots {x y : ℝ} (h : y ≤ x) :
    upperRoot (x+y) (x*y) = x ∧ lowerRoot (x+y) (x*y) = y := by
  unfold upperRoot lowerRoot
  rw [show (x+y)^2-4*(x*y) = (x-y)^2 by ring,sqrt_sq (sub_nonneg.mpr h)]
  constructor <;> ring

theorem root_power_sum {A : Sq (Fin 2)} (ha : A.PosDef) (t : ℝ) :
    (mpow A t).trace.re = (upperRoot A.trace.re A.det.re)^t +
      (lowerRoot A.trace.re A.det.re)^t := by
  have hs : A.trace.re = ha.1.eigenvalues 0 + ha.1.eigenvalues 1 := by
    rw [ha.1.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp
  rw [trace_two ha,hs,det_two ha]
  rcases le_total (ha.1.eigenvalues 1) (ha.1.eigenvalues 0) with h|h
  · rw [(scalar_roots h).1,(scalar_roots h).2]
  · rw [add_comm (ha.1.eigenvalues 0),mul_comm (ha.1.eigenvalues 0),
      (scalar_roots h).1,(scalar_roots h).2,add_comm]

theorem power_trace_slope (A : ℝ → Sq (Fin 2)) (ha : ∀ t, (A t).PosDef)
    {x y v : ℝ} (hy : 0 < y) (hxy : y ≤ x)
    (hs : (A 1).trace.re = x+y) (hd : (A 1).det.re = x*y)
    (hT : HasDerivAt (fun t => (A t).trace.re) v 1)
    (hD : ContinuousAt (fun t => (A t).det.re) 1) :
    HasDerivAt (fun t => (mpow (A t) t).trace.re) (v+x*log x+y*log y) 1 := by
  let T (t : ℝ) := (A t).trace.re
  let D (t : ℝ) := (A t).det.re
  let a (t : ℝ) := upperRoot (T t) (D t)
  let b (t : ℝ) := lowerRoot (T t) (D t)
  have hc : ContinuousAt T 1 := hT.continuousAt
  have hdisc : ContinuousAt (fun t => √(T t^2-4*D t)) 1 :=
    ((hc.pow 2).sub (continuousAt_const.mul hD)).sqrt
  have ha' : ContinuousAt a 1 := (hc.add hdisc).div_const _
  have hb' : ContinuousAt b 1 := (hc.sub hdisc).div_const _
  have hx : a 1 = x := by unfold a T D; rw [hs,hd,(scalar_roots hxy).1]
  have hy' : b 1 = y := by unfold b T D; rw [hs,hd,(scalar_roots hxy).2]
  have h := (hT.add (power_delta ha' (by rw [hx]; exact hy.trans_le hxy))).add
    (power_delta hb' (by rwa [hy']))
  rw [hx,hy'] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only [Pi.add_apply]
  rw [root_power_sum (ha t)]
  change a t ^ t + b t ^ t = T t + (a t ^ t-a t) + (b t ^ t-b t)
  have hab : a t + b t = T t := by unfold a b upperRoot lowerRoot; ring
  linarith only [hab]

end QCert
#print axioms QCert.power_delta
#print axioms QCert.upperRoot
#print axioms QCert.lowerRoot
#print axioms QCert.scalar_roots
#print axioms QCert.root_power_sum
#print axioms QCert.power_trace_slope
