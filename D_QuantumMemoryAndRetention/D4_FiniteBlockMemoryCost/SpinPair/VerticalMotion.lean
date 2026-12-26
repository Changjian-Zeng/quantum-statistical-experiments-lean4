import VerticalMajorant

noncomputable section
namespace AiryEquation
open Real MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

def line (r x : ℝ) := ∫ t, re r x t
def tangent (r x : ℝ) := ∫ t, dx r x t

theorem real_deriv {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (line r) (tangent r x) x ∧
    HasDerivAt (tangent r) (∫ t, term r x 0 t) x := by
  let C := height r x + 1
  have cx : Continuous (height r) := by unfold height; fun_prop
  have near : {y | height r y < C} ∈ 𝓝 x :=
    cx.continuousAt (gt_mem_nhds (show height r x < C by unfold C; linarith))
  have cr (y : ℝ) : Continuous (re r y) := by unfold re amp phase; fun_prop
  have cd (y : ℝ) : Continuous (dx r y) := by unfold dx amp phase; fun_prop
  have ct : Continuous (term r x 0) := by unfold term amp phase; fun_prop
  have maj := envelope_integrable hr C |r|
  have info := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := re r) (F' := dx r)
    near (Eventually.of_forall fun y => (cr y).aestronglyMeasurable) (both_int hr x).1
    (cd x).aestronglyMeasurable (by
      refine Eventually.of_forall fun t y hy => ?_
      rw [Real.norm_eq_abs]
      exact dx_bound le_rfl (le_of_lt hy) le_rfl t) maj
    (Eventually.of_forall fun t y _ => first r y t)
  refine ⟨info.2,?_⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := dx r)
    (F' := fun y => term r y 0) near
    (Eventually.of_forall fun y => (cd y).aestronglyMeasurable) info.1 ct.aestronglyMeasurable
    (by
      refine Eventually.of_forall fun t y hy => ?_
      rw [Real.norm_eq_abs]
      exact term_bound le_rfl (le_of_lt hy) le_rfl (by simp) t)
    maj (Eventually.of_forall fun t y _ => second r y t)).2

theorem move {r : ℝ} (hr : 0 < r) (x : ℝ) :
    Integrable (term r x x) ∧
    HasDerivAt (fun s => line s x) (∫ t, term r x x t) r := by
  let C := height r x + 1
  let M := |r|+|x|+1
  have cx : Continuous (fun s => height s x) := by unfold height; fun_prop
  have near : {s | r/2 < s ∧ height s x < C ∧ |s| < M} ∈ 𝓝 r := by
    have hc : ∀ᶠ s in 𝓝 r, height s x < C :=
      cx.continuousAt.eventually (gt_mem_nhds (show height r x < C by unfold C; linarith))
    have hm : ∀ᶠ s in 𝓝 r, |s| < M :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (show |r| < M by
        unfold M; linarith [abs_nonneg x]))
    exact (eventually_gt_nhds (half_lt_self hr)).and (hc.and hm)
  have cr (s : ℝ) : Continuous (re s x) := by unfold re amp phase; fun_prop
  have ct : Continuous (term r x x) := by unfold term amp phase; fun_prop
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => re s x) (F' := fun s => term s x x) near
    (Eventually.of_forall fun s => (cr s).aestronglyMeasurable) (both_int hr x).1
    ct.aestronglyMeasurable ?_ (envelope_integrable (half_pos hr) C M)
    (Eventually.of_forall fun t s _ => width s x t)
  refine Eventually.of_forall fun t s hs => ?_
  rw [Real.norm_eq_abs]
  exact term_bound hs.1.le hs.2.1.le hs.2.2.le (by unfold M; linarith [abs_nonneg r]) t

theorem vanish {r : ℝ} (hr : 0 < r) (x : ℝ) : (∫ t, term r x x t) = 0 := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => by_parts r x t) (move hr x).1.neg (both_int hr x).2
  simpa only [Pi.neg_apply,integral_neg,neg_eq_zero] using h

theorem independent {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : ℝ) :
    line r x = line s x := by
  have h (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : HasDerivAt (fun t => line t x) 0 u := by
    simpa only [vanish hu x] using (move hu x).2
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (f := fun t => line t x) (fun u hu => (h u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (h u hu).deriv) hr hs

theorem equation {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (tangent r) (x * line r x) x := by
  have k := (real_deriv hr x).2
  simp_rw [identity] at k
  rw [integral_add (move hr x).1 ((both_int hr x).1.const_mul x),vanish hr x,zero_add,
    integral_const_mul] at k
  exact k

end AiryEquation
