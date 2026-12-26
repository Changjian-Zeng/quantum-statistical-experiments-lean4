import SaddleExpansion

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleCenter AngleLocal AngleCircle
open ArcDifferential (Coord Expansion row col level atom point field logarithm)
set_option maxHeartbeats 2000000

def Data.center (p : Data) :=
  p.H * AngleContact.phase p.c p.s p.x p.y (log p.R)

def Data.linear (p : Data) (x : Coord) :=
  ((x.1-x.2.2)*log (p.c+p.s*p.R) + x.2.2*log (p.s-p.c*p.R) - x.2.1*log p.R)/p.t

def Data.correction (p : Data) : Expansion :=
  let i := X p.R
  let j := Y p.c p.s p.R
  let U := atom p.t (p.H*p.x) (p.H*i) row
  let V := atom p.t (p.H*(1-p.x)) (p.H*(1-i)) (level-row)
  let W := atom p.t (p.H*p.y) (p.H*j) col
  let Z := atom p.t (p.H*(1-p.y)) (p.H*(1-j)) (level-col)
  (((U.add V).add ((W.add Z).scale (-1))).scale (1/2)).add
    (Expansion.constant (p.center + log p.t))

def Data.h (p : Data) (x : Coord) := p.H + x.1/p.t
def Data.i (p : Data) (x : Coord) := p.H * p.x + x.2.1/p.t
def Data.j (p : Data) (x : Coord) := p.H * p.y + x.2.2/p.t
def Data.model (p : Data) (θ : ℝ) (x : Coord) :=
  AngleLocal.model p.c p.s p.R (p.h x) (p.i x) (p.j x) θ
def Data.full (p : Data) (θ : ℝ) (x : Coord) := log (p.model θ x)

variable {p : Data} {θ : ℝ}

theorem Data.centering (e : Interior p.c p.s p.R) (hh : 0 < p.H) (x : Coord) :
    p.correction.val x =
    BinomialRatio.logModel (p.h x) (p.i x) (p.j x) + p.center + p.linear x + log p.t := by
  have hi : p.H*(1-p.x) + (x.1-x.2.1)/p.t = p.h x - p.i x := by unfold h i; ring
  have hj : p.H*(1-p.y) + (x.1-x.2.2)/p.t = p.h x - p.j x := by unfold h j; ring
  have ha := X_range e.radius
  have hb := Y_range e
  have hs := e.plus
  have hr := e.minus
  have hp := e.radius
  have hden := den_pos p.R
  have fi : log (p.H*X p.R) = log p.H + (2*log p.R - log (1+p.R^2)) := by
    rw [log_mul hh.ne' ha.1.ne',X,log_div (by positivity) hden.ne',log_pow]; norm_num
  have gi : log (p.H*(1-X p.R)) = log p.H - log (1+p.R^2) := by
    rw [X_compl,log_mul hh.ne' (by positivity),log_div one_ne_zero hden.ne',log_one]; ring
  have fj : log (p.H*Y p.c p.s p.R) = log p.H + (2*log (p.s-p.c*p.R)-log (1+p.R^2)) := by
    rw [log_mul hh.ne' hb.1.ne',Y,log_div (by positivity) hden.ne',log_pow]; norm_num
  have gj : log (p.H*(1-Y p.c p.s p.R)) =
      log p.H + (2*log (p.c+p.s*p.R)-log (1+p.R^2)) := by
    rw [Y_compl e,log_mul hh.ne' (by positivity),log_div (by positivity) hden.ne',log_pow]; norm_num
  simp only [correction,Expansion.add,Expansion.scale,Expansion.constant,atom,point,
    LinearMap.sub_apply,show level x = x.1 from rfl, show row x = x.2.1 from rfl,
    show col x = x.2.2 from rfl,zero_add,fi,gi,fj,gj,hi,hj,BinomialRatio.logModel,
    linear]
  unfold h i j
  ring

theorem Data.phase_eq (e : Interior p.c p.s p.R) (ht : 0 < p.t) (x : Coord) (v : ℝ) :
    AngleLocal.phase p.c p.s p.R (p.h x) (p.i x) (p.j x) v =
      ((p.center + p.linear x : ℝ):ℂ) + (p.base v + p.line x v) := by
  have hx (v : ℝ) : AngleLocal.phase p.c p.s p.R (p.h x) (p.i x) (p.j x) v =
      AngleLocal.phase p.c p.s p.R p.H (p.H*p.x) (p.H*p.y) v + p.phase x v/(p.t:ℂ) := by
    unfold Data.phase AngleLocal.phase h i j
    push_cast
    ring
  have h₀ : p.phase x 0 / (p.t:ℂ) = (p.linear x:ℂ) := by
    have u : leftArg p.c p.s p.R 0 = ((p.c+p.s*p.R:ℝ):ℂ) := by
      simp [leftArg,AngleCircle.position]
    have v : rightArg p.c p.s p.R 0 = ((p.s-p.c*p.R:ℝ):ℂ) := by
      simp [rightArg,AngleCircle.position]
    rw [Data.phase,AngleLocal.phase,u,v,← Complex.ofReal_log e.plus.le,
      ← Complex.ofReal_log e.minus.le]
    unfold linear
    push_cast
    ring
  rw [hx,base,AngleCubic.delta,AngleJets.phase_zero e,line,score,mul_div_cancel₀ _ ht.ne',
    center,Complex.ofReal_add,← h₀]
  ring

theorem Data.factorization (e : Interior p.c p.s p.R) (ht : 0 < p.t) (θ : ℝ) (x : Coord) :
    p.model θ x = exp (BinomialRatio.logModel (p.h x) (p.i x) (p.j x)) *
      (exp (p.center+p.linear x) * p.t * field p.base p.line p.t θ [] x) := by
  unfold Data.model AngleLocal.model localArc density field
  simp_rw [Data.phase_eq e ht,Complex.exp_add,← Complex.ofReal_exp,Complex.re_ofReal_mul]
  simp only [List.map_nil,List.prod_nil,one_mul]
  rw [intervalIntegral.integral_const_mul]
  field_simp

theorem Data.full_eq (e : Interior p.c p.s p.R) (hh : 0 < p.H) (ht : 0 < p.t)
    (x : Coord) (hx : field p.base p.line p.t θ [] x ≠ 0) :
    p.full θ x = p.logArc θ x + p.correction.val x := by
  rw [full,Data.factorization e ht,log_mul (exp_pos _).ne' (by positivity),
    log_mul (by positivity) hx,log_mul (exp_pos _).ne' ht.ne',log_exp,log_exp,
    Data.centering e hh, logArc,logarithm]
  ring


end SaddleResponse

