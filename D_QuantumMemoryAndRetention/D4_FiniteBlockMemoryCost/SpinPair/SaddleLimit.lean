import SaddleResponse

noncomputable section
namespace SaddleResponse
open Real AngleContact AngleQuartic Filter Topology Set
open Complex (I)
set_option maxHeartbeats 1650000

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {L b θ : ℝ}

structure Regime (l : Filter ι) (p : ι → Data) (L b θ : ℝ) : Prop where
  cut : 0 < θ
  small : θ ≤ π/4
  ratio : 0 < L
  shape : ∀ᶠ n in l, Regular (p n) L
  vanishes : Tendsto (fun n => (p n).t) l (𝓝 0)
  scale : Tendsto (fun n => (p n).mass) l (𝓝 0)
  drift : Tendsto (fun n => (p n).drift) l (𝓝 0)
  third_limit : Tendsto (fun n => (p n).third) l (𝓝 b)

theorem Regime.step (g : Regime l p L b θ) (v : ℝ) :
    Tendsto (fun n => (p n).step v) l (𝓝 (cubic b v)) := by
  have e : Tendsto (fun n => errorBound L*(p n).t*v^4) l (𝓝 0) := by
    simpa using (g.vanishes.const_mul (errorBound L)).mul_const (v^4)
  have h : Tendsto (fun n => (p n).step v-cubic (p n).third v) l (𝓝 0) := by
    apply squeeze_zero_norm' _ e
    filter_upwards [g.shape,AngleCubic.small_angle g.vanishes v] with n k t
    exact step_bound k t
  have a : Tendsto (fun n => cubic (p n).third v) l (𝓝 (cubic b v)) :=
    (((g.third_limit.mul_const (v^3)).neg.div_const 6).ofReal.mul_const I)
  simpa only [sub_add_cancel,zero_add] using h.add a

theorem exp_quotient {x y : ι → ℂ} {t : ι → ℝ} {a b : ℂ}
    (ht : Tendsto t l (𝓝 0)) (hp : ∀ n, 0 < t n)
    (hx : Tendsto (fun n => (x n-y n)/(t n:ℂ)) l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun n => (Complex.exp (x n)-Complex.exp (y n))/(t n:ℂ)) l
      (𝓝 (a*Complex.exp b)) := by
  have h : Tendsto (fun n => x n-y n) l (𝓝 0) := by
    have g := hx.mul ht.ofReal
    rw [Complex.ofReal_zero,mul_zero] at g
    exact g.congr' (Eventually.of_forall fun n =>
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp n).ne'))
  have w : Tendsto (fun n => (Complex.exp (x n-y n)-1-(x n-y n))/(t n:ℂ)) l (𝓝 0) := by
    have e := hx.norm.mul h.norm
    rw [norm_zero,mul_zero] at e
    apply squeeze_zero_norm' _ e
    filter_upwards [h.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
    rw [dist_zero_right] at hn
    simp only [norm_div,div_mul_eq_mul_div,← pow_two]
    exact div_le_div_of_nonneg_right (Complex.norm_exp_sub_one_sub_id_le hn.le) (norm_nonneg _)
  have m := (w.add hx).mul hy.cexp
  rw [zero_add] at m
  apply m.congr'
  filter_upwards with n
  rw [← add_div,sub_add_cancel,div_mul_eq_mul_div,sub_mul,one_mul,← Complex.exp_add,sub_add_cancel]

theorem Regime.response (g : Regime l p L b θ) (v : ℝ) :
    Tendsto (fun n => (p n).response v) l
      (𝓝 (cubic b v * Complex.exp (normal 0 v))) := by
  have h : Continuous (fun x => normal x v) := by unfold normal; fun_prop
  exact exp_quotient g.scale (fun n => (p n).mass_pos) (g.step v)
    (h.continuousAt.tendsto.comp g.drift)

def Data.cutExp (p : Data) (θ v : ℝ) : ℂ :=
  (Ioc (-θ) θ).indicator (fun w => Complex.exp (p.exponent (w/p.t))) (p.t*v)

def Data.residual (p : Data) (θ v : ℝ) : ℂ :=
  (p.cutExp θ v - Complex.exp (normal p.drift v))/(p.mass:ℂ)

theorem Data.residual_eq {p : Data} {v : ℝ} (h : p.t*v ∈ Ioc (-θ) θ) :
    p.residual θ v = p.response v := by
  rw [residual,cutExp,indicator_of_mem h,mul_div_cancel_left₀ _ p.pos.ne']
  rfl

theorem Regime.residual (g : Regime l p L b θ) (v : ℝ) :
    Tendsto (fun n => (p n).residual θ v) l (𝓝 (cubic b v * Complex.exp (normal 0 v))) := by
  have h := g.vanishes.mul_const v
  rw [zero_mul] at h
  apply (g.response v).congr'
  filter_upwards [h.eventually_const_lt (neg_neg_of_pos g.cut),h.eventually_lt_const g.cut]
    with n hn hm
  exact (Data.residual_eq (p := p n) ⟨hn,hm.le⟩).symm

theorem Data.le_one (p : Data) : p.t/p.mass ≤ 1 := by
  have l : 0 < alpha p.c p.s p.R := div_pos (mul_pos p.inside.right p.inside.radius) p.inside.plus
  have h : alpha p.c p.s p.R < 1 := (div_lt_one p.inside.plus).mpr (lt_add_of_pos_left _ p.inside.left)
  have b : 0 < beta p.c p.s p.R := div_pos (mul_pos p.inside.left p.inside.radius) p.inside.minus
  have m : 0 ≤ p.y := p.range.1
  have j : 0 ≤ 1-p.y := sub_nonneg.mpr p.range.2
  rw [p.scale_eq,d₂,P,Q]
  refine (sub_le_self _ (by positivity)).trans ?_
  have k := mul_le_of_le_one_right l.le (show 1-alpha p.c p.s p.R ≤ 1 by linarith)
  exact (mul_le_of_le_one_right j (k.trans h.le)).trans (by linarith)

theorem tail_bound {p : Data} {v : ℝ} (h : p.t*v ∉ Ioc (-θ) θ) (ht : 0 < θ) :
    ‖p.residual θ v‖ ≤ (|v|/θ) * AngleVertical.majorant v := by
  have m : θ ≤ |p.t*v| := by
    by_contra! h'
    exact h (Ioo_subset_Ioc_self (abs_lt.mp h'))
  rw [abs_mul,abs_of_pos p.pos] at m
  have b : p.t ≤ p.mass := (div_le_one p.mass_pos).mp p.le_one
  have k := m.trans (mul_le_mul_of_nonneg_right b (abs_nonneg _))
  rw [Data.residual,Data.cutExp,indicator_of_notMem h,zero_sub,norm_div,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.mass_pos,div_eq_inv_mul]
  apply mul_le_mul _ (normal_bound p.drift v) (norm_nonneg _) (by positivity)
  rw [← one_div,div_le_div_iff₀ p.mass_pos ht,one_mul,mul_comm]
  exact k

end SaddleResponse

