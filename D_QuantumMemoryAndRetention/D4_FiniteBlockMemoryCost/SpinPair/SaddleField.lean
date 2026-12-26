import SaddleMixed

noncomputable section
namespace SaddleResponse
open Real Filter Topology Set MeasureTheory AngleContact AngleLocal AngleCircle
open ArcDifferential (Coord field Arc)
open scoped ComplexConjugate
set_option maxHeartbeats 1600000

def Data.base (p : Data) := AngleCubic.delta p.c p.s p.R p.H p.x p.y
def Data.line (p : Data) (d : Coord) (a : ℝ) := p.score d (a/p.t)
def Data.integrand (p : Data) (m : List Coord) (a : ℝ) :=
  p.weights m (a/p.t) * Complex.exp (p.base a)
def Data.quot (p : Data) (θ : ℝ) (m : List Coord) :=
  ArcDifferential.ratio p.base p.line p.t θ m 0
def Data.logArc (p : Data) (θ : ℝ) := ArcDifferential.logarithm p.base p.line p.t θ

variable {θ : ℝ}

theorem Data.arc (p : Data) (ha : 0 < θ) (hb : θ < π/2) : Arc p.base p.line θ := by
  refine ⟨ha.le,AngleTilt.delta_continuous p.inside hb _ _ _,?_,?_⟩
  · intro d
    have h (a : ℝ) : p.line d a = (p.phase d a-p.phase d 0)/(p.t:ℂ) := by
      rw [line,score,mul_div_cancel₀ _ p.pos.ne']
    simp_rw [funext h]
    have e (a : ℝ) (h : a ∈ Icc (-θ) θ) : ContinuousAt (p.phase d) a :=
      (rate_deriv p d ((abs_le.mpr h).trans_lt hb)).continuousAt
    exact ((continuousOn_of_forall_continuousAt e).sub continuousOn_const).div_const _
  intro d e a z
  simp only [line,score,phase,AngleLocal.phase,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  push_cast
  ring

theorem Data.integrand_continuous (p : Data) (ha : 0 < θ) (hb : θ < π/2) (m : List Coord) :
    ContinuousOn (p.integrand m) (Icc (-θ) θ) := by
  have u := p.arc ha hb
  have a : ContinuousOn (fun t => p.weights m (t/p.t)) (Icc (-θ) θ) := by
    induction m with
    | nil => exact continuousOn_const
    | cons d m ih => exact (u.inc d).mul ih
  exact a.mul (Complex.continuous_exp.comp_continuousOn u.base)

theorem Data.phase_conj (p : Data) (d : Coord) {t : ℝ} (ht : |t| < π/2) :
    p.phase d (-t) = conj (p.phase d t) := by
  have u : leftArg p.c p.s p.R (-t) = conj (leftArg p.c p.s p.R t) := by
    simp [leftArg,position_neg]
  have v : rightArg p.c p.s p.R (-t) = conj (rightArg p.c p.s p.R t) := by
    simp [rightArg,position_neg]
  have h := p.inside
  obtain ⟨a,b⟩ := branch h.left h.right h.radius h.inside ht
  rw [phase,AngleLocal.phase,AngleLocal.phase,u,v,
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi a),
    Complex.log_conj _ (Complex.slitPlane_arg_ne_pi b)]
  simp

theorem Data.integrand_conj (p : Data) (m : List Coord) {a : ℝ} (ha : |a| < π/2) :
    p.integrand m (-a) = conj (p.integrand m a) := by
  have z (d : Coord) : p.phase d 0 = conj (p.phase d 0) := by
    simpa using p.phase_conj d (show |(0:ℝ)| < π/2 by simpa using pi_div_two_pos)
  have k (d : Coord) : p.line d (-a) = conj (p.line d a) := by
    simp only [line,score,mul_div_cancel₀ _ p.pos.ne',p.phase_conj d ha,map_div₀,map_sub,
      Complex.conj_ofReal,← z d]
  have w : p.weights m (-a/p.t) = conj (p.weights m (a/p.t)) := by
    induction m with
    | nil => simp [weights]
    | cons d m ih =>
      change p.line d (-a)*p.weights m (-a/p.t) = conj (p.line d a * p.weights m (a/p.t))
      rw [k,ih,map_mul]
  let d : Coord := (p.H,p.H*p.x,p.H*p.y)
  have b : p.base (-a) = conj (p.base a) := by
    change p.phase d (-a)-p.phase d 0 = conj (p.phase d a-p.phase d 0)
    rw [p.phase_conj d ha,map_sub,← z d]
  rw [integrand,integrand,w,b,map_mul,Complex.exp_conj]

theorem Data.real_integral (p : Data) (ha : 0 < θ) (hb : θ < π/2) (m : List Coord) :
    (∫ t in -θ..θ, p.integrand m t) = ((∫ t in -θ..θ, (p.integrand m t).re : ℝ):ℂ) := by
  have c := p.integrand_continuous ha hb m
  rw [← uIcc_of_le (neg_le_self ha.le)] at c
  have ok := c.intervalIntegrable (μ := volume)
  let f := fun t => (p.integrand m t).im
  have odd : (∫ t in -θ..θ, f (-t)) = ∫ t in -θ..θ, -f t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    unfold f
    rw [p.integrand_conj m ((arc_angle ha.le ht).trans_lt hb),Complex.conj_im]
  rw [intervalIntegral.integral_comp_neg,neg_neg,intervalIntegral.integral_neg] at odd
  have z : (∫ t in -θ..θ, f t) = 0 := by linarith only [odd]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact (Complex.reCLM.intervalIntegral_comp_comm ok).symm
  · rw [Complex.ofReal_im,← z]
    exact (Complex.imCLM.intervalIntegral_comp_comm ok).symm

theorem Data.mixed_eq (p : Data) (ha : 0 < θ) (hb : θ < π/2) (m : List Coord) :
    p.mixed θ m = ((2*π*field p.base p.line p.t θ m 0:ℝ):ℂ) := by
  have j (v : ℝ) : p.weights m v * p.cutExp θ v =
      (Ioc (-θ) θ).indicator (p.integrand m) (p.t*v) := by
    unfold cutExp
    by_cases h : p.t*v ∈ Ioc (-θ) θ
    · rw [indicator_of_mem h,indicator_of_mem h,integrand,mul_div_cancel_left₀ _ p.pos.ne']
      rfl
    rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  have f : (∫ v : ℝ, p.weights m v * p.cutExp θ v) =
      (p.t⁻¹:ℝ) • ∫ t in -θ..θ, p.integrand m t := by
    simp_rw [j]
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr p.pos),
      integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (neg_le_self ha.le)]
  have z (t : ℝ) : p.line 0 t = 0 := by simp [line,score,phase,AngleLocal.phase]
  rw [mixed,f,p.real_integral ha hb,Complex.real_smul]
  simp only [field,z,add_zero]
  unfold integrand weights line
  push_cast
  field_simp [p.pos.ne',Real.pi_pos.ne']

theorem Data.empty (p : Data) (θ : ℝ) : p.mixed θ [] = p.moment θ 0 := by
  simp [mixed,moment,weights,monomial]

theorem Data.quot_eq (p : Data) (ha : 0 < θ) (hb : θ < π/2) (m : List Coord) :
    (p.quot θ m:ℂ) = p.mixed θ m / p.moment θ 0 := by
  rw [← p.empty,p.mixed_eq ha hb,p.mixed_eq ha hb,← Complex.ofReal_div,
    mul_div_mul_left _ _ (by positivity : 2*π ≠ 0)]
  rfl

end SaddleResponse

