import ArcRemainder

noncomputable section
namespace ArcDifferential
open Real Filter Topology AngleContact AngleCenter AngleLocal
set_option maxHeartbeats 2000000

def level : Form := LinearMap.fst ℝ ℝ (ℝ × ℝ)
def row : Form := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
def col : Form := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))

def Node.center (p : Node) :=
  p.H * AngleContact.phase p.c p.s (X p.r) p.y (log p.radius)

def Node.linear (p : Node) (x : Coord) :=
  ((x.1-x.2.2)*log (p.c+p.s*p.r) + x.2.2*log (p.s-p.c*p.r) - x.2.1*log p.r)/p.t

def Node.correction (p : Node) : Expansion :=
  let i := X p.r
  let j := Y p.c p.s p.r
  let U := atom p.t (p.H*i) (p.H*i) row
  let V := atom p.t (p.H*(1-i)) (p.H*(1-i)) (level-row)
  let W := atom p.t (p.H*p.y) (p.H*j) col
  let Z := atom p.t (p.H*(1-p.y)) (p.H*(1-j)) (level-col)
  (((U.add V).add ((W.add Z).scale (-1))).scale (1/2)).add
    (Expansion.constant (p.center + log p.t))

def Node.h (p : Node) (x : Coord) := p.H + x.1/p.t
def Node.i (p : Node) (x : Coord) := p.H * X p.r + x.2.1/p.t
def Node.j (p : Node) (x : Coord) := p.H * p.y + x.2.2/p.t
def Node.model (p : Node) (θ : ℝ) (x : Coord) :=
  AngleLocal.model p.c p.s p.radius (p.h x) (p.i x) (p.j x) θ
def Node.full (p : Node) (θ : ℝ) (x : Coord) := log (p.model θ x)

variable {p : Node} {θ : ℝ}

theorem Node.centering (e : Interior p.c p.s p.r) (hh : 0 < p.H) (x : Coord) :
    p.correction.val x =
    BinomialRatio.logModel (p.h x) (p.i x) (p.j x) + p.center + p.linear x + log p.t := by
  have hi : p.H*(1-X p.r) + (x.1-x.2.1)/p.t = p.h x - p.i x := by unfold h i; ring
  have hj : p.H*(1-p.y) + (x.1-x.2.2)/p.t = p.h x - p.j x := by unfold h j; ring
  have ha := X_range e.radius
  have hb := Y_range e
  have hs := e.plus
  have hr := e.minus
  have hp := e.radius
  have hden := den_pos p.r
  have fi : log (p.H*X p.r) = log p.H + (2*log p.r - log (1+p.r^2)) := by
    rw [log_mul hh.ne' ha.1.ne',X,log_div (by positivity) hden.ne',log_pow]; norm_num
  have gi : log (p.H*(1-X p.r)) = log p.H - log (1+p.r^2) := by
    rw [X_compl,log_mul hh.ne' (by positivity),log_div one_ne_zero hden.ne',log_one]; ring
  have fj : log (p.H*Y p.c p.s p.r) = log p.H + (2*log (p.s-p.c*p.r)-log (1+p.r^2)) := by
    rw [log_mul hh.ne' hb.1.ne',Y,log_div (by positivity) hden.ne',log_pow]; norm_num
  have gj : log (p.H*(1-Y p.c p.s p.r)) =
      log p.H + (2*log (p.c+p.s*p.r)-log (1+p.r^2)) := by
    rw [Y_compl e,log_mul hh.ne' (by positivity),log_div (by positivity) hden.ne',log_pow]; norm_num
  simp only [correction,Expansion.add,Expansion.scale,Expansion.constant,atom,point,
    LinearMap.sub_apply,show level x = x.1 from rfl, show row x = x.2.1 from rfl,
    show col x = x.2.2 from rfl,zero_add,fi,gi,fj,gj,hi,hj,BinomialRatio.logModel,
    linear]
  unfold h i j
  ring

theorem Node.phase_eq (e : Interior p.c p.s p.r) (ht : 0 < p.t) (x : Coord) (v : ℝ) :
    AngleLocal.phase p.c p.s p.radius (p.h x) (p.i x) (p.j x) v =
      ((p.center + p.linear x : ℝ):ℂ) + (p.base v + p.line x v) := by
  have hx := AngleDirectional.phase_eq e.radius ht p.c p.s p.H (X p.r) p.y
    x.1 x.2.1 x.2.2 1 v
  have hw := AngleBridge.inside e ht
  simp only [AngleDirectional.phaseShift,AngleDirectional.baseValue,
    AngleJets.phase_zero hw,← Complex.ofReal_log e.plus.le,← Complex.ofReal_log e.minus.le,
    Complex.ofReal_one,one_mul] at hx
  unfold center linear base line weight h i j radius
  rw [← hx]
  push_cast
  rw [one_div,inv_mul_eq_div,inv_mul_eq_div,inv_mul_eq_div]
  ring

theorem Node.factorization (e : Interior p.c p.s p.r) (ht : 0 < p.t) (θ : ℝ) (x : Coord) :
    p.model θ x = exp (BinomialRatio.logModel (p.h x) (p.i x) (p.j x)) *
      (exp (p.center+p.linear x) * p.t * field p.base p.line p.t θ [] x) := by
  unfold Node.model AngleLocal.model localArc density field
  simp_rw [Node.phase_eq e ht,Complex.exp_add,← Complex.ofReal_exp,Complex.re_ofReal_mul]
  simp only [List.map_nil,List.prod_nil,one_mul]
  rw [intervalIntegral.integral_const_mul]
  field_simp

theorem Node.full_eq (e : Interior p.c p.s p.r) (hh : 0 < p.H) (ht : 0 < p.t)
    (x : Coord) (hx : field p.base p.line p.t θ [] x ≠ 0) :
    p.full θ x = p.logArc θ x + p.correction.val x := by
  rw [full,Node.factorization e ht,log_mul (exp_pos _).ne' (by positivity),
    log_mul (by positivity) hx,log_mul (exp_pos _).ne' ht.ne',log_exp,log_exp,
    Node.centering e hh, logArc,logarithm]
  ring

variable {ι : Type*} {l : Filter ι} {P : ι → Node} {C S R a : ℝ}

theorem Regime.correction_flat (g : Regime l P C S R a θ) :
    Flat l (fun n => (P n).correction) := by
  have hx : Tendsto (fun n => X (P n).r) l (𝓝 (X R)) :=
    (g.hr.pow 2).div ((g.hr.pow 2).const_add 1) (den_pos _).ne'
  have hy := AngleNormalize.coordinate_limit g.base (Eventually.of_forall g.inside)
    g.hc g.hs g.hr g.ht (Eventually.of_forall g.eq) g.arg
  have hY := Y_limit g.hc g.hs g.hr
  have hr := X_range g.base.radius
  have hs := Y_range g.base
  have u := (g.arg.mul ((q_limit g.base g.hc g.hs g.hr).div (B_limit g.base g.hc g.hs g.hr)
    (B_pos g.base).ne')).mul g.ht
  rw [mul_zero] at u
  have v : Tendsto (fun n => (Y (P n).c (P n).s (P n).r - (P n).y)/(P n).t) l (𝓝 0) := by
    apply u.congr'
    filter_upwards with n
    have hn := g.pos n
    rw [deviation (y := (P n).y) (g.inside n) (g.eq n) (a := (P n).offset) rfl]
    simp only [Pi.div_apply]
    field_simp
  have U := g.flat hr.1 hx hx (by simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := l))) row
  have V := g.flat (sub_pos.mpr hr.2) (hx.const_sub 1) (hx.const_sub 1)
    (by simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := l))) (level-row)
  have W := g.flat hs.1 hy hY (by simpa only [← neg_div,neg_sub,neg_zero] using v.neg) col
  have Z := g.flat (sub_pos.mpr hs.2) (hy.const_sub 1) (hY.const_sub 1)
    (by simpa only [sub_sub_sub_cancel_left] using v) (level-col)
  exact (((U.add V).add ((W.add Z).scale (-1))).scale (1/2)).add
    (flat_const (fun n => (P n).center+log (P n).t))

end ArcDifferential

