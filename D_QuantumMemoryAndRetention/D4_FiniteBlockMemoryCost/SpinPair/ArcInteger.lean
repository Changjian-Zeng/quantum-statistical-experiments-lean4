import ArcRectangle

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact AngleLocal AngleArc AngleCircle
set_option maxHeartbeats 1700000

structure Index where
  N : ℕ
  i : ℕ
  j : ℕ
  size : 0 < N
  side : j ≤ N

def Index.place (z : Index) (p : Node) := p.loc z.N z.i z.j
def Index.entry (z : Index) (p : Node) := AngleCircle.entry p.c p.s z.N z.i z.j
def Index.value (z : Index) (p : Node) (θ : ℝ) :=
  AngleLocal.model p.c p.s p.radius z.N z.i z.j θ
def Index.measure (z : Index) (p : Node) := center p.c p.s p.radius z.N z.j
def Index.integral (z : Index) (p : Node) (θ : ℝ) := arc p.c p.s p.radius z.N z.i z.j θ

variable {p : Node} {θ : ℝ}

theorem Index.identity (z : Index) (e : Active p θ) :
    z.integral p θ / (p.t * z.measure p) =
    field p.base p.line p.t θ [] (z.place p) / exp (p.line (z.place p) 0).re := by
  let x := z.place p
  have ht := e.scale
  have hi : p.i x = z.i := by simp [Node.i,x,place,Node.loc,mul_div_cancel_right₀ _ ht.ne']
  have hj : p.j x = z.j := by simp [Node.j,x,place,Node.loc,mul_div_cancel_right₀ _ ht.ne']
  have hh : p.h x = z.N := by simp [Node.h,x,place,Node.loc,mul_div_cancel_right₀ _ ht.ne']
  have hw : Interior p.c p.s p.radius := AngleBridge.inside e.inside ht
  have hr := hw.radius
  have hm : 0 < z.measure p := center_pos hw.plus hw.minus _ _
  have a := Node.factorization e.inside ht θ x
  unfold Node.model AngleLocal.model at a
  rw [hi,hj,hh,local_integer hw.left hw.right hw.radius hw.inside e.low.le e.high z.i z.side] at a
  have j : (p.radius^z.i)⁻¹ * z.integral p θ =
      exp (p.center+p.linear x) * p.t * field p.base p.line p.t θ [] x :=
    mul_left_cancel₀ (exp_pos _).ne' a
  have b : p.base 0 = 0 := by simp [Node.base,AngleCubic.delta]
  have c : (p.line x 0).im = 0 := by
    have l := Node.phase_eq e.inside ht x 0
    rw [hi,hj,hh,b,zero_add] at l
    have u := congrArg Complex.im l
    have m : leftArg p.c p.s p.radius 0 = ((p.c+p.s*p.radius:ℝ):ℂ) :=
      by simp [leftArg,position]
    have n : rightArg p.c p.s p.radius 0 = ((p.s-p.c*p.radius:ℝ):ℂ) :=
      by simp [rightArg,position]
    rw [AngleLocal.phase,m,n,← Complex.ofReal_log hw.plus.le,← Complex.ofReal_log hw.minus.le] at u
    simpa [Complex.mul_im] using u.symm
  have l := integer_real hw.left hw.right hr hw.inside
    (show |(0:ℝ)| < π/2 by simpa using Real.pi_div_two_pos) z.i z.side
  unfold density at l
  rw [AngleCubic.orbit_zero,Complex.ofReal_re,← hh,← hi,← hj,
    Node.phase_eq e.inside ht,b,zero_add,Complex.exp_re,
    Complex.add_re,Complex.add_im,Complex.ofReal_im,Complex.ofReal_re,c,
    zero_add,cos_zero,mul_one,exp_add] at l
  have m : exp (p.center+p.linear x) * exp (p.line x 0).re =
      (p.radius^z.i)⁻¹ * z.measure p := l
  change z.integral p θ / (p.t * z.measure p) =
    field p.base p.line p.t θ [] x / exp (p.line x 0).re
  rw [div_eq_div_iff (by positivity) (exp_pos _).ne']
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hr.ne'))
  rw [← mul_assoc,j]
  linear_combination (p.t * field p.base p.line p.t θ [] x) * m

variable {ι : Type*} {l : Filter ι} {P : ι → Node} {C S R a : ℝ} {z : ι → Index}

structure Indices (l : Filter ι) (P : ι → Node) (z : ι → Index) : Prop where
  close : Tendsto (fun n => (z n).place (P n)) l (𝓝 0)

theorem Regime.integer_limit [l.IsCountablyGenerated] (g : Regime l P C S R a θ)
    (hz : Indices l P z) :
    Tendsto (fun n => (z n).integral (P n) θ / ((P n).t * (z n).measure (P n))) l
      (𝓝 (exp (a-1/3)*AiryEquation.value a)) := by
  have h := g.weight_limit hz.close 0
  simp only [slope,AngleDirectional.coefficient,Prod.fst_zero,Prod.snd_zero,sub_zero,
    zero_mul,Complex.ofReal_zero] at h
  have w := (continuous_exp.tendsto _).comp (Complex.continuous_re.continuousAt.tendsto.comp h)
  rw [Complex.zero_re,exp_zero] at w
  have r := (g.local_zero hz.close).div w one_ne_zero
  rw [div_one] at r
  apply r.congr'
  filter_upwards with n
  simpa only [Node.line,zero_div] using! ((z n).identity (g.active n)).symm

theorem Regime.integer_scales (g : Regime l P C S R a θ) (hz : Indices l P z) :
    Tendsto (fun n => ((z n).N:ℝ)*(P n).t^3) l (𝓝 (1/q C S R)) ∧
    Tendsto (fun n => ((z n).i:ℝ)/(z n).N) l (𝓝 (X R)) ∧
    Tendsto (fun n => ((z n).j:ℝ)/(z n).N) l (𝓝 (Y C S R)) ∧
    Tendsto (fun n => (P n).H/(z n).N) l (𝓝 1) := by
  have hp := one_div_pos.mpr (q_pos g.base)
  have hy := AngleNormalize.coordinate_limit g.base (Eventually.of_forall g.inside)
    g.hc g.hs g.hr g.ht (Eventually.of_forall g.eq) g.arg
  have hx : Tendsto (fun n => X (P n).r) l (𝓝 (X R)) :=
    (g.hr.pow 2).div ((g.hr.pow 2).const_add 1) (den_pos _).ne'
  have ht : Tendsto (fun n => (P n).H*(P n).t^3) l (𝓝 (1/q C S R)) := by
    apply ((tendsto_const_nhds (x := (1:ℝ))).div
      (AngleCenter.q_limit g.base g.hc g.hs g.hr) (q_pos g.base).ne').congr'
    filter_upwards with n
    apply (div_eq_iff (q_pos (g.inside n)).ne').mpr
    linear_combination -(g.eq n)
  have A := ht.add (hz.close.fst_nhds.mul (g.ht.pow 2))
  have B := (hx.mul ht).add (hz.close.snd_nhds.fst_nhds.mul (g.ht.pow 2))
  have D := (hy.mul ht).add (hz.close.snd_nhds.snd_nhds.mul (g.ht.pow 2))
  simp only [Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,Index.place,Node.loc] at A B D
  have u : Tendsto (fun n => ((z n).N:ℝ)*(P n).t^3) l (𝓝 (1/q C S R)) := by
    exact A.congr' (Eventually.of_forall fun n => by ring)
  have r := B.div u hp.ne'
  have s := D.div u hp.ne'
  have t := ht.div u hp.ne'
  rw [mul_div_cancel_right₀ _ hp.ne'] at r s
  rw [div_self hp.ne'] at t
  refine ⟨u,?_,?_,?_⟩
  · apply r.congr'
    filter_upwards with n
    have hn := g.pos n
    simp only [Pi.div_apply]
    field_simp
    ring
  · apply s.congr'
    filter_upwards with n
    have hn := g.pos n
    simp only [Pi.div_apply]
    field_simp
    ring
  apply t.congr'
  filter_upwards with n
  exact mul_div_mul_right _ _ (pow_pos (g.pos n) 3).ne'

end ArcDifferential

