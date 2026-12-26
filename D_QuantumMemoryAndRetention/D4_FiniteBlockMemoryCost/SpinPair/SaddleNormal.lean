import SaddleMoment

noncomputable section
namespace SaddleResponse
open Real Filter Topology Set MeasureTheory
open Complex (I)
set_option maxHeartbeats 2000000

def kernel (k : ℕ) (u v : ℝ) := monomial k v * Complex.exp (normal u v)

theorem kernel_derivative (k : ℕ) (u v : ℝ) :
    HasDerivAt (kernel k u) (Complex.I * (kernel (k+1) u v + (u:ℂ)*kernel k u v +
      (k:ℂ)*kernel (k-1) u v)) v := by
  have a : HasDerivAt (fun w : ℝ => (w:ℂ)) 1 v := by simpa using (hasDerivAt_id' v).ofReal_comp
  have b := (a.mul_const Complex.I).pow k
  have e : HasDerivAt (normal u) (Complex.I*((v:ℂ)*Complex.I+u)) v := by
    have m := (((hasDerivAt_id' v).pow 2).neg.div_const 2).ofReal_comp
    have t := (((hasDerivAt_id' v).const_mul u).ofReal_comp).mul_const Complex.I
    convert! m.add t using 1
    norm_num
    rw [mul_add,← mul_assoc, mul_comm Complex.I (v:ℂ),mul_assoc,Complex.I_mul_I]
    ring
  convert! b.mul e.cexp using 1
  simp only [kernel,monomial,pow_succ,Pi.pow_apply]
  ring

theorem recurrence (k : ℕ) (u : ℝ) :
    gaussian (k+1) u + (u:ℂ)*gaussian k u + (k:ℂ)*gaussian (k-1) u = 0 := by
  have m (n : ℕ) : Integrable (kernel n u) := integrable_gaussian n u
  have h : Integrable (fun x => kernel (k+1) u x + (u:ℂ)*kernel k u x) := (m (k+1)).add ((m k).const_mul (u:ℂ))
  have r := integral_eq_zero_of_hasDerivAt_of_integrable (kernel_derivative k u)
    ((h.add ((m (k-1)).const_mul (k:ℂ))).const_mul Complex.I) (m k)
  rw [integral_const_mul,mul_eq_zero] at r
  have j := r.resolve_left Complex.I_ne_zero
  change (∫ x, ((kernel (k+1) u x + (u:ℂ)*kernel k u x) + (k:ℂ)*kernel (k-1) u x)) = 0 at j
  rw [integral_add h ((m (k-1)).const_mul (k:ℂ)),integral_add (m (k+1)) ((m k).const_mul (u:ℂ)),
    integral_const_mul,integral_const_mul] at j
  exact j

theorem gaussian_zero : gaussian 0 0 ≠ 0 := by
  have j (v : ℝ) : monomial 0 v * Complex.exp (normal 0 v) =
      ((exp (-(1/2:ℝ)*v^2):ℝ):ℂ) := by
    simp only [monomial,pow_zero,one_mul,normal,zero_mul,Complex.ofReal_zero,add_zero,
      Complex.ofReal_exp]
    congr 2
    ring
  unfold gaussian
  simp_rw [j]
  rw [integral_complex_ofReal,integral_gaussian]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem gaussian_one (u : ℝ) : gaussian 1 u = -(u:ℂ)*gaussian 0 u := by
  have j := recurrence 0 u
  norm_num at j
  linear_combination j

theorem gaussian_two (u : ℝ) : gaussian 2 u = ((u:ℂ)^2-1)*gaussian 0 u := by
  have j := recurrence 1 u
  norm_num [gaussian_one] at j
  linear_combination j

theorem gaussian_three (u : ℝ) : gaussian 3 u = (3*(u:ℂ)-(u:ℂ)^3)*gaussian 0 u := by
  have j := recurrence 2 u
  norm_num [gaussian_one,gaussian_two] at j
  linear_combination j

theorem gaussian_four : gaussian 4 0 = 3*gaussian 0 0 := by
  have j := recurrence 3 0
  norm_num [gaussian_two] at j
  linear_combination j

theorem gaussian_five : gaussian 5 0 = 0 := by
  have j := recurrence 4 0
  norm_num [gaussian_three] at j
  exact j

theorem gaussian_six : gaussian 6 0 = -15*gaussian 0 0 := by
  have j := recurrence 5 0
  norm_num [gaussian_four] at j
  linear_combination j

theorem gaussian_continuous (k : ℕ) : Continuous (gaussian k) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun t v => monomial k v * Complex.exp (normal t v))
    (fun v => |v|^k*AngleVertical.majorant v)
    (Eventually.of_forall fun t => (integrable_gaussian k t).aestronglyMeasurable)
    ?_ (AngleMoment.gaussian_power k) ?_
  · exact Eventually.of_forall fun t => Eventually.of_forall fun v => by
      rw [norm_mul,norm_monomial]
      exact mul_le_mul_of_nonneg_left (normal_bound t v) (by positivity)
  exact Eventually.of_forall fun v => (show Continuous (fun t =>
    monomial k v * Complex.exp (normal t v)) by unfold normal; fun_prop).continuousAt

end SaddleResponse

