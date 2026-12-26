import AiryPowerBound

noncomputable section
namespace AngleAffine
open Real MeasureTheory Filter Topology

theorem kernel_deriv (k : ℕ) (a v : ℝ) :
    HasDerivAt (fun x => kernel k x v) (kernel (k+1) a v) a := by
  have hc : HasDerivAt (fun x : ℝ => (x:ℂ)*Z v) (Z v) a := by
    simpa using ((hasDerivAt_id' a).ofReal_comp.mul_const (Z v))
  have e := ((hc.const_add (-((Z v)^3)/3)).cexp.const_mul ((Z v)^k))
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a e
  convert! h using 1
  change ((Z v)^(k+1) * Complex.exp _).re =
    ((Z v)^k * (Complex.exp _ * Z v)).re
  rw [pow_succ,mul_assoc,mul_comm (Z v)]

theorem differentiate (k : ℕ) (a : ℝ) :
    HasDerivAt (moment k) (moment (k+1) a) a := by
  have near : {x | a-1 < x} ∈ 𝓝 a := lt_mem_nhds (show a-1 < a by linarith)
  have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel k) (F' := kernel (k+1))
    near (Eventually.of_forall fun x => (kernel_continuous k x).aestronglyMeasurable)
    (kernel_integrable k a) (kernel_continuous (k+1) a).aestronglyMeasurable
    (by
      refine Eventually.of_forall fun v x hx => ?_
      change a-1 < x at hx
      exact kernel_bound (k+1) (show 1/3-x ≤ 1/3-a+1 by linarith) v)
    (envelope_integrable (k+1) (1/3-a+1))
    (Eventually.of_forall fun v x _ => kernel_deriv k x v)
  exact e.2.const_mul _

theorem moment_zero (a : ℝ) : moment 0 a = AiryEquation.value a := by
  have e (v : ℝ) : kernel 0 a v = AiryEquation.re 1 a v := by
    rw [kernel_eq,pow_zero,one_mul,AiryContour.kernel_re]
    rfl
  simp_rw [moment,e,AiryEquation.value,AiryEquation.line]

theorem moment_eq (k : ℕ) (a : ℝ) :
    moment k a = iteratedDeriv k AiryEquation.value a := by
  induction k generalizing a with
  | zero => simpa using moment_zero a
  | succ k ih =>
    rw [iteratedDeriv_succ,← funext ih,(differentiate k a).deriv]

end AngleAffine