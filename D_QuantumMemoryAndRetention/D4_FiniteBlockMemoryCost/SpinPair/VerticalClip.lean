import VerticalRow

noncomputable section
namespace AngleVertical
open Real MeasureTheory Set AngleCircle AngleArc

def Row.truncated (p : Row) (a : ℝ) : ℝ → ℝ :=
  (Ioc (-a) a).indicator (fun t => (orbit p.c p.s p.R p.N p.i p.j t).re / p.M)

def Row.clipped (p : Row) (a v : ℝ) := p.truncated a (p.lam*v)

theorem Row.clipped_measurable (p : Row) (a : ℝ) : Measurable (p.clipped a) := by
  have e : Continuous (fun t => (orbit p.c p.s p.R p.N p.i p.j t).re / p.M) :=
    (Complex.continuous_re.comp (continuous_orbit _ _ _ _ _ _)).div_const _
  exact (e.measurable.indicator measurableSet_Ioc).comp
    (show Measurable (fun v => p.lam*v) by fun_prop)

theorem Row.clipped_eq (p : Row) {a v : ℝ} (hv : p.lam*v ∈ Ioc (-a) a) :
    p.clipped a v = p.profile v := by
  rw [clipped,truncated,indicator_of_mem hv,profile]

theorem Row.clipped_bound (p : Row) (hc : 1 ≤ curve p.c p.s p.R p.N p.j * p.lam^2)
    {a : ℝ} (ha : a ≤ π) (v : ℝ) : ‖p.clipped a v‖ ≤ exp (-(2/π^2)*v^2) := by
  by_cases hv : p.lam*v ∈ Ioc (-a) a
  · rw [p.clipped_eq hv]
    exact p.profile_bound hc ((abs_le.mpr ⟨hv.1.le,hv.2⟩).trans ha)
  rw [clipped,truncated,indicator_of_notMem hv,norm_zero]
  exact (exp_pos _).le

theorem Row.change_variable (p : Row) {a : ℝ} (ha : 0 ≤ a) :
    (2*π)⁻¹ * (∫ v, p.clipped a v) = p.value a/(p.lam*p.M) := by
  have e : (∫ v, p.clipped a v) = p.lam⁻¹ * ∫ t, p.truncated a t := by
    unfold clipped
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr p.positive),smul_eq_mul]
  rw [e,truncated,integral_indicator measurableSet_Ioc,integral_div,value,arc,
    intervalIntegral.integral_of_le (neg_le_self ha)]
  ring

end AngleVertical