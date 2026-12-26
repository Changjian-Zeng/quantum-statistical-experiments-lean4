import TiltLimit
import Joint
import Boundary
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
open Filter Real Matrix
open scoped Topology ComplexOrder
namespace QCert

def leftKL : ℝ := (1-noise)*tiltKL large small (1/2) + noise*tiltKL freq rare 1
def rightKL : ℝ := tiltKL freq rare noise

theorem endpoints_strict : 0 < rightKL ∧ rightKL < leftKL := by
  have hq : 0 < noise := by norm_num [noise]
  have hr : 0 < rare := by norm_num [rare,noise]
  have hf : rare < freq := by norm_num [freq,rare,noise]
  have hs : 0 < small := by norm_num [small,noise]
  have hl : small < large := by norm_num [small,large,noise]
  have hu : noise < 1 := by norm_num [noise]
  have hc : 0 < tiltKL large small (1/2) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hl)) (sub_pos.mpr (log_lt_log hs hl))
  constructor
  · exact mul_pos (mul_pos hq (sub_pos.mpr hf)) (sub_pos.mpr (log_lt_log hr hf))
  · have he : rightKL = noise*tiltKL freq rare 1 := by unfold rightKL tiltKL; ring
    rw [he,leftKL]
    exact lt_add_of_pos_left _ (mul_pos (sub_pos.mpr hu) hc)

theorem first_slope :
    HasDerivAt (fun t => (sandTrace leftR leftS t).re) leftKL 1 := by
  have h := tilt_slope (h := 1/2) (x := large) (y := small) (by norm_num [small,noise])
    (by norm_num [small,large,noise]) (by norm_num) (by norm_num)
  have k := tilt_slope (h := 1) (x := freq) (y := rare) (by norm_num [rare,noise])
    (by norm_num [rare,freq,noise]) (by norm_num) (by norm_num)
  rw [tilt_one] at k
  refine ((h.const_mul (1-noise)).add (k.const_mul noise)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ) < 1)] with t ht
  dsimp only [Pi.add_apply]
  rw [(first_split ht).1,Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]

theorem second_slope :
    HasDerivAt (fun t => (sandTrace rightR rightS t).re) rightKL 1 := by
  exact tilt_slope (x := freq) (y := rare) (h := noise) (by norm_num [rare,noise])
    (by norm_num [freq,rare,noise]) (by norm_num [noise]) (by norm_num [noise])

theorem at_one {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I}
    (ha : A.PosDef) (hB : B.PosDef) (hA : A.trace = 1) : (sandTrace A B 1).re = 1 := by
  have h0 : mpow B 0 = 1 := by
    rw [mpow_eq hB.1]
    simp only [realDiag,Real.rpow_zero,Complex.ofReal_one,diagonal_one,Matrix.mul_one]
    exact Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
  have he : sandMat A B 1 = A := by simp [sandMat,h0]
  rw [sandTrace,he,mpow_one ha,hA,Complex.one_re]

theorem renyi_limit {I : Type} [Fintype I] [DecidableEq I] {A B : Sq I} {l : ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (he : A.trace = 1)
    (hd : HasDerivAt (fun t => (sandTrace A B t).re) l 1) :
    Tendsto (renyi A B) (𝓝[≠] 1) (𝓝 l) := by
  have ho := at_one ha hb he
  have hh := hd.log (by simp [ho])
  have hr := hasDerivAt_iff_tendsto_slope.mp hh
  simp only [ho,div_one] at hr
  refine hr.congr' (Eventually.of_forall fun t => ?_)
  rw [slope_def_field]
  simp only [ho,log_one,sub_zero,renyi]

theorem left_limit : Tendsto (renyi leftR leftS) (𝓝[≠] 1) (𝓝 leftKL) :=
  renyi_limit leftR_valid.1 leftS_valid.1 leftR_valid.2 first_slope

theorem right_limit : Tendsto (renyi rightR rightS) (𝓝[≠] 1) (𝓝 rightKL) :=
  renyi_limit rightR_valid.1 rightS_valid.1 rightR_valid.2 second_slope

def rawRatio (t : ℝ) := paperD leftR leftS t / paperD rightR rightS t

def orderRatio (t : ℝ) := if t = 0 ∨ t = 1 then leftKL / rightKL else rawRatio t

theorem regular_ratio {t : ℝ} (ht : QRate.regular t) :
    rawRatio t = renyi leftR leftS (max t (1-t)) / renyi rightR rightS (max t (1-t)) := by
  refine Eq.trans ?_ (QRate.regular_quot (renyi leftR leftS) (renyi rightR rightS) ht)
  exact paper_ratio leftR_valid.1 leftS_valid.1 rightR_valid.1 rightS_valid.1
    (fun _ h _ => reverse_left (by linarith)) (fun s _ _ => reverse_right s) ht

theorem order_strict (t : ℝ) : 1 < orderRatio t := by
  unfold orderRatio
  split
  · exact (one_lt_div endpoints_strict.1).mpr endpoints_strict.2
  next ht =>
    have hne : QRate.regular t := not_or.mp ht
    rw [regular_ratio hne]
    have hp : 0 < max t (1-t) := by
      linarith only [le_max_left t (1-t),le_max_right t (1-t)]
    have hn : max t (1-t) ≠ 1 := by
      rcases max_choice t (1-t) with e|e
      · rw [e]
        exact hne.2
      · rw [e]
        exact fun h => hne.1 (by linarith)
    have h := all_orders hp hn
    exact (one_lt_div h.2).mpr h.1

theorem order_lower : 1 ≤ ⨅ t : ℝ, orderRatio t :=
  le_ciInf fun t => (order_strict t).le

theorem central_ratio_limit :
    Tendsto (fun t => renyi leftR leftS t / renyi rightR rightS t)
      (𝓝[≠] 1) (𝓝 (leftKL / rightKL)) :=
  left_limit.div right_limit endpoints_strict.1.ne'

theorem ratio_one : Tendsto rawRatio (𝓝[≠] 1) (𝓝 (orderRatio 1)) := by
  simp only [orderRatio,or_true,ite_true]
  refine central_ratio_limit.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)).filter_mono nhdsWithin_le_nhds] with t ht h
  have h' : 1/2 < t := h
  rw [regular_ratio ⟨by linarith,ht⟩,max_eq_left (by linarith)]

theorem ratio_zero : Tendsto rawRatio (𝓝[≠] 0) (𝓝 (orderRatio 0)) := by
  simp only [orderRatio,true_or,ite_true]
  have hs : Tendsto (fun t : ℝ => 1-t) (𝓝[≠] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt (fun t : ℝ => 1-t) 0 := continuousAt_const.sub continuousAt_id
      simpa only [sub_zero] using (h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact show 1-x ≠ 1 from fun e => (show x ≠ 0 from hx) (by linarith)
  refine (central_ratio_limit.comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with t ht h
  have h' : t < 1/2 := h
  rw [regular_ratio ⟨ht,by linarith⟩,max_eq_right (by linarith)]
  rfl

end QCert
#print axioms QCert.leftKL
#print axioms QCert.rightKL
#print axioms QCert.endpoints_strict
#print axioms QCert.first_slope
#print axioms QCert.second_slope
#print axioms QCert.at_one
#print axioms QCert.renyi_limit
#print axioms QCert.left_limit
#print axioms QCert.right_limit
#print axioms QCert.rawRatio
#print axioms QCert.orderRatio
#print axioms QCert.regular_ratio
#print axioms QCert.order_strict
#print axioms QCert.order_lower
#print axioms QCert.central_ratio_limit
#print axioms QCert.ratio_one
#print axioms QCert.ratio_zero
