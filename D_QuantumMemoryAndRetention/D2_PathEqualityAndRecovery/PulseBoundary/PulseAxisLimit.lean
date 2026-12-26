import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
namespace QuantumCommon
open Filter Topology Complex

def pulseAxisCoordinate (q : ℝ) : ℂ := ((1 - (q:ℂ))/(1 + (q:ℂ))) * I

theorem pulse_axis_value (t : ℝ) :
    tan (Real.pi * ((t:ℂ)*I) / 4) =
      pulseAxisCoordinate (Real.exp (-Real.pi*t/2)) := by
  let a := Real.pi*t/4
  have eq : (Real.pi:ℂ) * ((t:ℂ)*I) / 4 = (a:ℂ)*I := by unfold a; push_cast; ring
  have ed : Real.exp (-Real.pi*t/2) = Real.exp (-a) / Real.exp a := by
    rw [← Real.exp_sub]
    congr 1
    unfold a
    ring
  rw [eq,tan_mul_I,← ofReal_tanh,pulseAxisCoordinate,ed,Real.tanh_eq]
  congr 1
  rw [ofReal_div,ofReal_add,ofReal_sub,ofReal_div]
  have hn := Complex.ofReal_ne_zero.mpr (Real.exp_pos a).ne'
  rw [← div_self hn]
  rw [← sub_div,← add_div,div_div_div_cancel_right₀ hn]

theorem pulse_axis_analytic : AnalyticAt ℝ pulseAxisCoordinate 0 := by
  have h : AnalyticAt ℝ (fun q : ℝ => (q:ℂ)) 0 := ofRealCLM.analyticAt _
  exact ((analyticAt_const.sub h).div (analyticAt_const.add h) (by simp)).mul analyticAt_const

theorem pulse_axis_end : pulseAxisCoordinate 0 = I := by simp [pulseAxisCoordinate]

end QuantumCommon
