import SaddleLimit

noncomputable section
namespace SaddleResponse
open Real Filter Topology Set MeasureTheory
open Complex (I)
set_option maxHeartbeats 1900000

def monomial (k : ℕ) (v : ℝ) := ((v:ℂ)*I)^k

def gaussian (k : ℕ) (u : ℝ) := ∫ v : ℝ, monomial k v * Complex.exp (normal u v)

def Data.moment (p : Data) (θ : ℝ) (k : ℕ) :=
  ∫ v : ℝ, monomial k v * p.cutExp θ v

theorem norm_monomial (k : ℕ) (v : ℝ) : ‖monomial k v‖ = |v|^k := by
  rw [monomial,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem integrable_gaussian (k : ℕ) (u : ℝ) :
    Integrable (fun v => monomial k v * Complex.exp (normal u v)) := by
  have g := AngleMoment.gaussian_power k
  apply g.mono'
  · unfold monomial normal
    fun_prop
  exact Eventually.of_forall fun v => by
    rw [norm_mul,norm_monomial]
    exact mul_le_mul_of_nonneg_left (normal_bound u v) (by positivity)

theorem Data.measurable (p : Data) (θ : ℝ) : Measurable (p.residual θ) := by
  have e : Measurable (fun w => Complex.exp (p.exponent (w/p.t))) := by
    unfold exponent AngleCubic.delta AngleLocal.phase AngleLocal.leftArg AngleLocal.rightArg
      AngleCircle.position
    fun_prop
  have m : Measurable (p.cutExp θ) :=
    (e.indicator measurableSet_Ioc).comp (show Measurable (fun v => p.t*v) by fun_prop)
  exact (m.sub (show Measurable (fun v => Complex.exp (normal p.drift v)) by
    unfold normal; fun_prop)).div_const _

def envelope (θ L b : ℝ) (k : ℕ) (v : ℝ) :=
  |v|^k * ((|v|/θ + 2*((|b|+1)*|v|^3/6 + AngleQuartic.errorBound L*v^4))*
    AngleVertical.majorant v)

theorem integrable_envelope (θ L b : ℝ) (k : ℕ) : Integrable (envelope θ L b k) := by
  have m := ((AngleMoment.gaussian_power (k+1)).div_const θ).add
    (((((AngleMoment.gaussian_power (k+3)).const_mul (|b|+1)).div_const 6).add
      ((AngleMoment.gaussian_power (k+4)).const_mul (AngleQuartic.errorBound L))).const_mul 2)
  apply m.congr
  filter_upwards with v
  simp only [envelope,Pi.add_apply,pow_add]
  rw [show |v|^4 = v^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]]
  ring

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {L b θ : ℝ}

theorem Regime.bound (g : Regime l p L b θ) (k : ℕ) :
    ∀ᶠ n in l, ∀ v : ℝ,
      ‖monomial k v * (p n).residual θ v‖ ≤ envelope θ L b k v := by
  filter_upwards [g.shape,g.vanishes.eventually_lt_const zero_lt_one,
    g.third_limit.abs.eventually_lt_const (lt_add_one _)] with n e t r v
  rw [envelope,norm_mul,norm_monomial]
  have hv : 0 ≤ AngleVertical.majorant v := (exp_pos _).le
  have hθ := g.cut
  have hl := AngleQuartic.errorBound_pos g.ratio
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases h : (p n).t*v ∈ Ioc (-θ) θ
  · rw [Data.residual_eq h]
    apply (response_bound e g.ratio ((abs_le.mpr ⟨h.1.le,h.2⟩).trans g.small) t.le).trans
    apply mul_le_mul_of_nonneg_right _ hv
    apply le_add_of_nonneg_of_le (by positivity)
    gcongr
  exact (tail_bound h hθ).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hv)

theorem Data.response_integral (p : Data) (θ : ℝ) (k : ℕ)
    (h : Integrable (fun v => monomial k v * p.residual θ v)) :
    (∫ v, monomial k v * p.residual θ v) =
      (p.moment θ k - gaussian k p.drift)/(p.mass:ℂ) := by
  have g := integrable_gaussian k p.drift
  have j : Integrable (fun v => monomial k v * p.cutExp θ v) := by
    apply ((h.mul_const (p.mass:ℂ)).add g).congr
    filter_upwards with v
    simp only [Pi.add_apply,residual,mul_div_assoc',div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr p.mass_pos.ne')]
    field_simp [p.mass_pos.ne']
    ring
  unfold moment gaussian residual
  rw [← integral_sub j g,← integral_div]
  simp_rw [← mul_div_assoc,mul_sub]

theorem Regime.first_correction [l.IsCountablyGenerated] (g : Regime l p L b θ) (k : ℕ) :
    Tendsto (fun n => ((p n).moment θ k-gaussian k (p n).drift)/((p n).mass:ℂ)) l
      (𝓝 ((b:ℂ)/6 * gaussian (k+3) 0)) := by
  let F := fun n v => monomial k v * (p n).residual θ v
  have m (n : ι) : AEStronglyMeasurable (F n) volume :=
    ((show Measurable (monomial k) by unfold monomial; fun_prop).mul
      ((p n).measurable θ)).aestronglyMeasurable
  have e := integrable_envelope θ L b k
  have h := tendsto_integral_filter_of_dominated_convergence (F := F)
    (f := fun v => monomial k v * (cubic b v * Complex.exp (normal 0 v)))
    (envelope θ L b k) (Eventually.of_forall m) ((g.bound k).mono fun _ hn =>
      Eventually.of_forall hn) e (Eventually.of_forall fun v => (g.residual v).const_mul _)
  have eq (v : ℝ) : monomial k v * (cubic b v * Complex.exp (normal 0 v)) =
      (b:ℂ)/6 * (monomial (k+3) v * Complex.exp (normal 0 v)) := by
    simp only [monomial,cubic,pow_add,mul_pow,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq]; ring]
    push_cast
    ring
  simp_rw [eq] at h
  rw [integral_const_mul] at h
  apply h.congr'
  filter_upwards [g.bound k] with n hn
  exact (p n).response_integral θ k (e.mono' (m n) (Eventually.of_forall hn))

end SaddleResponse

