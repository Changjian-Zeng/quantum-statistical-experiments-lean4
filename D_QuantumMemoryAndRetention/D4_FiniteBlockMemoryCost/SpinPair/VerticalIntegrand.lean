import Tables
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace AiryEquation
open Real MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

def height (r x : ℝ) := r^3/3 - r*x
def amp (r x t : ℝ) := exp (height r x - r*t^2)
def phase (r x t : ℝ) := t^3/3 + (x-r^2)*t
def re (r x t : ℝ) := amp r x t * cos (phase r x t)
def im (r x t : ℝ) := amp r x t * sin (phase r x t)
def dx (r x t : ℝ) := amp r x t * (-r*cos (phase r x t) - t*sin (phase r x t))
def term (r x z t : ℝ) := amp r x t *
    ((r^2-z-t^2)*cos (phase r x t) + 2*r*t*sin (phase r x t))

theorem first (r x t : ℝ) : HasDerivAt (fun y => re r y t) (dx r x t) x := by
  have h := hasDerivAt_id' x
  have a := ((((h.const_mul r).const_sub (r^3/3)).sub_const (r*t^2))).exp
  have p := (((h.sub_const (r^2)).mul_const t).const_add (t^3/3))
  convert a.fun_mul p.cos using 1
  · rfl
  unfold dx amp height phase
  ring

theorem second (r x t : ℝ) : HasDerivAt (fun y => dx r y t) (term r x 0 t) x := by
  have h := hasDerivAt_id' x
  have a := (((h.const_mul r).const_sub (r^3/3)).sub_const (r*t^2)).exp
  have p := (((h.sub_const (r^2)).mul_const t).const_add (t^3/3))
  convert a.fun_mul ((p.cos.const_mul (-r)).sub (p.sin.const_mul t)) using 1
  · rfl
  simp only [term, amp, height, phase, Pi.sub_apply]
  ring

theorem width (r x t : ℝ) : HasDerivAt (fun s => re s x t) (term r x x t) r := by
  have h := hasDerivAt_id' r
  have a := ((((h.pow 3).div_const 3).sub (h.mul_const x)).sub (h.mul_const (t^2))).exp
  have p := ((((h.pow 2).const_sub x).mul_const t).const_add (t^3/3))
  convert a.fun_mul p.cos using 1
  · rfl
  norm_num [term,amp,height,phase,Pi.pow_apply]
  ring

theorem by_parts (r x t : ℝ) : HasDerivAt (im r x) (-(term r x x t)) t := by
  have h := hasDerivAt_id' t
  have a := (((h.pow 2).const_mul r).const_sub (height r x)).exp
  have p := ((h.pow 3).div_const 3).add (h.const_mul (x-r^2))
  convert a.fun_mul p.sin using 1
  · rfl
  norm_num [term,amp,phase,Pi.pow_apply]
  ring

theorem identity (r x t : ℝ) : term r x 0 t = term r x x t + x * re r x t := by
  unfold term re
  ring

end AiryEquation
