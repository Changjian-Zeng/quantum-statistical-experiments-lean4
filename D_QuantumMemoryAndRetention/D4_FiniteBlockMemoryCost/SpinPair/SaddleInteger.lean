import SaddleRectangle

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleLocal AngleArc AngleCircle
open ArcDifferential (Index Coord field)
set_option maxHeartbeats 1650000

def Data.place (p : Data) (z : Index) := p.loc z.N z.i z.j
def Data.entry (p : Data) (z : Index) := AngleCircle.entry p.c p.s z.N z.i z.j
def Data.value (p : Data) (z : Index) (θ : ℝ) := AngleLocal.model p.c p.s p.R z.N z.i z.j θ
def Data.measure (p : Data) (z : Index) := AngleArc.center p.c p.s p.R z.N z.j
def Data.integral (p : Data) (z : Index) (θ : ℝ) := AngleCircle.arc p.c p.s p.R z.N z.i z.j θ

structure Anchor (p : Data) (z : Index) : Prop where
  height : p.H = z.N
  row : p.H*p.x = z.i
  col : p.H*p.y = z.j

variable {p : Data} {z : Index} {θ : ℝ}

theorem Data.place_eq (p : Data) (z : Index) :
    p.h (p.place z) = z.N ∧ p.i (p.place z) = z.i ∧ p.j (p.place z) = z.j := by
  simp [h,i,j,place,loc,mul_div_cancel_right₀ _ p.pos.ne']

theorem Valid.anchor (h : Valid p (p.place z)) : Anchor (p.move (p.place z)) z := by
  rw [h.move]
  exact ⟨(p.place_eq z).1,by simpa [shift,mul_div_cancel₀ _ h.h.ne'] using (p.place_eq z).2.1,
    by simpa [shift,mul_div_cancel₀ _ h.h.ne'] using (p.place_eq z).2.2⟩

theorem Anchor.curve_eq (h : Anchor p z) : curve p.c p.s p.R z.N z.j * p.t^2 = 1 := by
  rw [curve,Nat.cast_sub z.side,← h.height,← h.col]
  have k := p.scale
  rw [d₂,P_eq p.inside,Q_eq p.inside] at k
  unfold bend
  convert! k using 1
  ring

theorem Anchor.identity (h : Anchor p z) (e : Active p θ) :
    p.integral z θ / (p.t * p.measure z) = field p.base p.line p.t θ [] 0 := by
  have ht := p.pos
  have hw := p.inside
  have hr := hw.radius
  have hm : 0 < p.measure z := center_pos hw.plus hw.minus _ _
  have a := Data.factorization hw ht θ 0
  unfold Data.model AngleLocal.model at a
  simp only [Data.h,Data.i,Data.j,Prod.fst_zero,Prod.snd_zero,zero_div,add_zero,
    h.row,h.col,Data.linear,sub_zero,zero_mul] at a
  rw [h.height,local_integer hw.left hw.right hw.radius hw.inside e.low.le e.high z.i z.side] at a
  have j : (p.R^z.i)⁻¹ * p.integral z θ =
      exp p.center * p.t * field p.base p.line p.t θ [] 0 :=
    mul_left_cancel₀ (exp_pos _).ne' a
  have l := integer_real hw.left hw.right hr hw.inside
    (show |(0:ℝ)| < π/2 by simpa using Real.pi_div_two_pos) z.i z.side
  unfold density at l
  rw [AngleCubic.orbit_zero,Complex.ofReal_re,← h.height,← h.row,← h.col,
    AngleJets.phase_zero hw,← Complex.ofReal_exp,Complex.ofReal_re] at l
  have m : exp p.center = (p.R^z.i)⁻¹ * p.measure z := l
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hr.ne'))
  rw [j,m]
  ring

end SaddleResponse

