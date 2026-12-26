import VerticalMotion
import AiryContour
import AiryMixed
import AiryTail

noncomputable section
namespace AiryEquation
open Real MeasureTheory Set Filter AiryMixed
open scoped Topology
set_option maxHeartbeats 1500000

def value (x : ℝ) := (2*π)⁻¹ * line 1 x
def velocity (x : ℝ) := (2*π)⁻¹ * tangent 1 x

theorem on_vertical (r x : ℝ) (hr : 0 < r) :
    AiryContour.value r x = (value x : ℂ) := by
  rw [AiryContour.value_real r x hr, value, ← independent hr one_pos x]
  rfl

theorem ode : AiryTail.equation value velocity := by
  refine ⟨fun x => ((real_deriv one_pos x).1.const_mul _),fun x => ?_⟩
  have h := (equation one_pos x).const_mul ((2*π)⁻¹)
  rw [mul_left_comm] at h
  exact h

theorem solve (x : ℝ) :
    deriv value x = velocity x ∧ deriv (deriv value) x = x * value x := by
  have h : deriv value = velocity := funext fun y => (ode.1 y).deriv
  exact ⟨(ode.1 x).deriv,by rw [h]; exact (ode.2 x).deriv⟩

theorem saddle {x : ℝ} (hx : 0 < x) : value x =
    exp (-(2*x*√x)/3) / (2*π) * ∫ t : ℝ, exp (-√x * t^2) * cos (t^3/3) := by
  have sq := Real.sq_sqrt hx.le
  have H : height (√x) x = -(2*x*√x)/3 := by
    rw [height, pow_succ, sq]
    ring
  have h (t : ℝ) : re (√x) x t =
      exp (-(2*x*√x)/3) * (exp (-√x * t^2) * cos (t^3/3)) := by
    rw [re,amp,phase,H,sq,sub_self,zero_mul,add_zero,sub_eq_add_neg,← neg_mul (√x) (t^2),
      Real.exp_add,mul_assoc]
  rw [value,independent one_pos (Real.sqrt_pos.mpr hx) x,line]
  simp_rw [h]
  rw [integral_const_mul]
  ring

theorem representation : AiryTail.representation value := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact saddle hx

theorem solution : AirySlope.Solution value velocity :=
  AiryTail.solution_of_integral ode representation

theorem signs {x : ℝ} (hx : 0 ≤ x) :
    let f := fun y => log (value y)
    0 < value x ∧ deriv value x < 0 ∧
      deriv f x < 0 ∧ deriv (deriv f) x < 0 ∧ 0 < deriv (deriv (deriv f)) x := by
  exact ⟨solution.positive x hx, (solve x).1.trans_lt (AirySlope.B_negative solution hx),
    AirySlope.log_signs solution hx⟩

theorem critical_range :
    ∃ r > 0, ∀ M : ℝ, 0 ≤ M → ∀ k V : ℝ, 0 < k → k ≤ V →
      ∃ η > 0, ∃ μ > 0, ∃ ν > 0, ∀ (f e : Field3) (t x y : ℝ),
      along f t x y → along e t x y → f t x y ∈ Icc (-r) M →
      speeds k V f t x y → curvature η f t x y → errors η e t x y →
      0 < value (f t x y) ∧ along (composite value f e) t x y ∧
        bounds μ ν (composite value f e) t x y :=
  mixed_window solution

end AiryEquation
