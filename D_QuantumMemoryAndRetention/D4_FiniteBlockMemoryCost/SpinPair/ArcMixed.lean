import ArcDifferential

noncomputable section
namespace ArcDifferential
open Real Filter Topology Set MeasureTheory AngleContact AngleScore AngleCubic AngleNormalize
set_option maxHeartbeats 1600000

structure Node where
  c : ℝ
  s : ℝ
  r : ℝ
  t : ℝ
  H : ℝ
  y : ℝ

def Node.radius (p : Node) := p.r*exp (-p.t)
def Node.offset (p : Node) := AngleShift.arg p.c p.s p.r p.y p.H p.t
def Node.base (p : Node) := delta p.c p.s p.radius p.H (X p.r) p.y
def Node.weight (p : Node) (d : Coord) := score p.c p.s p.r p.t d.1 d.2.1 d.2.2
def Node.line (p : Node) (d : Coord) (v : ℝ) := p.weight d (v/p.t)
def Node.moment (p : Node) (θ : ℝ) (m : List Coord) := field p.base p.line p.t θ m 0
def Node.logArc (p : Node) (θ : ℝ) := logarithm p.base p.line p.t θ
def Node.multiplier (p : Node) (m : List Coord) (v : ℝ) :=
  (m.map (fun d => p.weight d v)).prod

def slope (c s r : ℝ) (d : Coord) := AngleDirectional.coefficient c s r d.1 d.2.1 d.2.2

theorem Node.arc {p : Node} {θ : ℝ} (e : Interior p.c p.s p.r) (ht : 0 < p.t)
    (ha : 0 < θ) (hb : θ < π/2) : Arc p.base p.line θ := by
  refine ⟨ha.le, AngleTilt.delta_continuous (AngleBridge.inside e ht) hb _ _ _,
    fun d => AngleDirectional.continuous_score e ht hb _ _ _,?_⟩
  intro d f a z
  simp only [Node.line,Node.weight,AngleScore.score,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  push_cast
  ring

theorem Node.integral (p : Node) (θ : ℝ) (m : List Coord) :
    p.moment θ m = AngleMoment.integral p.c p.s p.radius p.H (X p.r) p.y p.t θ
      (p.multiplier m) := by
  have h (t : ℝ) : p.line 0 t = 0 := by simp [line,weight,score]
  simp only [moment,field,h,add_zero]
  rfl

variable {ι : Type*} {l : Filter ι} {p : ι → Node} {C S R a θ : ℝ}

structure Regime (l : Filter ι) (p : ι → Node) (C S R a θ : ℝ) : Prop where
  arc : 0 < θ
  small : θ < π/2
  base : Interior C S R
  inside : ∀ n, Interior (p n).c (p n).s (p n).r
  hc : Tendsto (fun n => (p n).c) l (𝓝 C)
  hs : Tendsto (fun n => (p n).s) l (𝓝 S)
  hr : Tendsto (fun n => (p n).r) l (𝓝 R)
  ht : Tendsto (fun n => (p n).t) l (𝓝 0)
  pos : ∀ n, 0 < (p n).t
  eq : ∀ n, (p n).H*q (p n).c (p n).s (p n).r*(p n).t^3 = 1
  range : ∀ n, (p n).y ∈ Icc (0:ℝ) 1
  arg : Tendsto (fun n => (p n).offset) l (𝓝 a)

theorem Regime.weight_limit (g : Regime l p C S R a θ)
    {d : ι → Coord} {D : Coord} (h : Tendsto d l (𝓝 D)) (v : ℝ) :
    Tendsto (fun n => (p n).weight (d n) v) l
      (𝓝 (((slope C S R D):ℂ)*(-1+(v:ℂ)*Complex.I))) := by
  have b := g.base
  have hp := Eventually.of_forall (f := l) g.pos
  have f := quotient_limit (left_min b) g.hc (g.hs.mul g.hr) g.ht hp v
  have k := quotient_limit (right_min b) g.hs (g.hc.mul g.hr).neg g.ht hp v
  have w := ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (h.fst_nhds.sub h.snd_nhds.snd_nhds)).mul f).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp h.snd_nhds.snd_nhds).mul k)
  have j := w.sub ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    h.snd_nhds.fst_nhds).mul_const (Z v))
  unfold Node.weight
  simp_rw [score_eq]
  convert! j using 2
  unfold slope AngleDirectional.coefficient alpha beta Z
  rw [← sub_eq_add_neg,neg_div]
  push_cast
  ring

theorem Regime.weight_bound (g : Regime l p C S R a θ)
    {d : ι → Coord} {D : Coord} (h : Tendsto d l (𝓝 D)) :
    ∃ K > 0, ∀ᶠ n in l, ∀ v : ℝ, |(p n).t*v| ≤ θ →
      ‖(p n).weight (d n) v‖ ≤ K*(1+|v|) := by
  have hp := Eventually.of_forall (f := l) g.pos
  obtain ⟨A,hA,f⟩ := uniform_bound (left_min g.base) g.hc (g.hs.mul g.hr) hp g.small
  obtain ⟨B,hB,k⟩ := uniform_bound (right_min g.base) g.hs (g.hc.mul g.hr).neg hp g.small
  have o := ((((h.fst_nhds.sub h.snd_nhds.snd_nhds).abs.mul_const A).add
    (h.snd_nhds.snd_nhds.abs.mul_const B)).add h.snd_nhds.fst_nhds.abs)
  refine ⟨|D.1-D.2.2| *A+|D.2.2| *B+|D.2.1|+1,by positivity,?_⟩
  filter_upwards [f,k,o.eventually_lt_const (lt_add_one _)] with n hn hm he v hv
  apply (score_estimate (hn v hv) (hm v hv) (d n).1 (d n).2.1 (d n).2.2).trans
  exact mul_le_mul_of_nonneg_right he.le (by positivity)

theorem Node.measurable (p : Node) (m : List Coord) : Measurable (p.multiplier m) := by
  induction m with
  | nil => exact (show Measurable (fun _ : ℝ => (1:ℂ)) from measurable_const)
  | cons d m ih =>
    exact (score_measurable p.c p.s p.r p.t d.1 d.2.1 d.2.2).mul ih

variable {J : Type*} {d : J → ι → Coord} {D : J → Coord}

theorem Regime.mixed_bound (g : Regime l p C S R a θ) (h : ∀ j, Tendsto (d j) l (𝓝 (D j)))
    (m : List J) :
    ∃ K > 0, ∀ᶠ n in l, ∀ v : ℝ, |(p n).t*v| ≤ θ →
      ‖(p n).multiplier (m.map (fun j => d j n)) v‖ ≤ K*(1+|v|)^m.length := by
  induction m with
  | nil =>
    exact ⟨1,one_pos,Eventually.of_forall fun n v _ => by simp [Node.multiplier]⟩
  | cons j m ih =>
    obtain ⟨K,hK,hk⟩ := ih
    obtain ⟨B,hB,hb⟩ := g.weight_bound (h j)
    refine ⟨B*K,mul_pos hB hK,?_⟩
    filter_upwards [hk,hb] with n k b v hv
    change ‖(p n).weight (d j n) v * (p n).multiplier (m.map (fun i => d i n)) v‖ ≤ _
    rw [norm_mul,List.length_cons,pow_succ]
    exact (mul_le_mul (b v hv) (k v hv) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem Regime.mixed_limit (g : Regime l p C S R a θ) (h : ∀ j, Tendsto (d j) l (𝓝 (D j)))
    (m : List J) (v : ℝ) :
    Tendsto (fun n => (p n).multiplier (m.map (fun j => d j n)) v) l
      (𝓝 ((((m.map (fun j => slope C S R (D j))).prod:ℝ):ℂ) *
        (-1+(v:ℂ)*Complex.I)^m.length)) := by
  induction m with
  | nil => simp [Node.multiplier]; exact tendsto_const_nhds
  | cons j m ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,Complex.ofReal_mul]
    convert! (g.weight_limit (h j) v).mul ih using 2
    ring

theorem vertical (b a : ℝ) (k : ℕ) :
    (2*π)⁻¹ * (∫ v : ℝ,
      ((b:ℂ)*(-1+(v:ℂ)*Complex.I)^k * Complex.exp (target a v)).re) =
    b * (exp (a-1/3) * iteratedDeriv k AiryEquation.value a) := by
  rw [← AngleWeighted.vertical_eq,← AngleMoment.vertical_identity]
  simp_rw [mul_assoc (b:ℂ),Complex.re_ofReal_mul]
  rw [integral_const_mul,mul_left_comm]

variable [l.IsCountablyGenerated]

theorem Regime.limit (g : Regime l p C S R a θ) (h : ∀ j, Tendsto (d j) l (𝓝 (D j)))
    (m : List J) :
    Tendsto (fun n => (p n).moment θ (m.map (fun j => d j n))) l
      (𝓝 ((m.map (fun j => slope C S R (D j))).prod *
        (exp (a-1/3) * iteratedDeriv m.length AiryEquation.value a))) := by
  obtain ⟨_,o,b,f,z⟩ := AngleShift.limits g.base (Eventually.of_forall g.inside)
    g.hc g.hs g.hr g.ht (Eventually.of_forall g.pos) (Eventually.of_forall g.eq) g.arg
  have hw : Tendsto (fun n => (p n).radius) l (𝓝 R) := by
    have hy := g.hr.mul ((Real.continuous_exp.tendsto _).comp g.ht.neg)
    rw [neg_zero,exp_zero,mul_one] at hy
    exact hy
  obtain ⟨L,u,v⟩ := AngleTransition.bounded g.base g.hc g.hs hw
  obtain ⟨K,_,hk⟩ := g.mixed_bound h m
  rw [← vertical]
  simp_rw [Node.integral]
  exact AngleMoment.general_limit g.arc g.small g.pos
    (fun n => AngleBridge.inside (g.inside n) (g.pos n))
    (fun n => AngleCenter.size_pos (g.inside n) (g.pos n) (g.eq n))
    (fun n => (g.range n).1) (fun n => (g.range n).2)
    u v g.ht z o b f (fun n => (p n).measurable _) hk (g.mixed_limit h m)

end ArcDifferential

