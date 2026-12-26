import SaddleLog
import ArcCentering

noncomputable section
namespace SaddleResponse
open Real Filter Topology AngleContact AngleCenter
set_option maxHeartbeats 1600000

def Data.loss (p : Data) := p.t / p.mass

theorem Data.loss_pos (p : Data) : 0 < p.loss := div_pos p.pos p.mass_pos

def shiftX (c s r : ℝ) := X r*(1-X r)/q c s r

def shiftY (c s r : ℝ) := B c s r*Y c s r*(1-Y c s r)/q c s r

theorem Data.exact_shift (p : Data) :
    (p.x-X p.R)/p.loss = shiftX p.c p.s p.R - p.drift*p.t ∧
    (Y p.c p.s p.R-p.y)/p.loss = shiftY p.c p.s p.R := by
  have h := p.inside
  have f := h.left
  have g := h.right
  have k := h.radius
  have u := h.plus
  have v₀ := h.minus
  have d := den_pos p.R
  have z := q_pos h
  have t := p.pos
  have w := p.large
  have a : P p.c p.s p.R = (P p.c p.s p.R+Q p.c p.s p.R)*Y p.c p.s p.R := by
    have c := contact_flat h
    unfold d₂ at c
    linarith only [c]
  have b : (Y p.c p.s p.R-p.y)/p.loss = shiftY p.c p.s p.R := by
    have r : Y p.c p.s p.R-p.y = p.loss * Y p.c p.s p.R / P p.c p.s p.R := by
      rw [eq_div_iff (by rw [P_eq h]; positivity),loss,p.scale_eq,curvature h]
      linear_combination (Y p.c p.s p.R-p.y)*a
    rw [r,mul_div_assoc,mul_div_cancel_left₀ _ p.loss_pos.ne',shiftY,P_eq h,
      Y_compl h,q,B,v]
    field_simp
  refine ⟨?_,b⟩
  have m : p.x-X p.R = B p.c p.s p.R*(Y p.c p.s p.R-p.y) - d₁ p.c p.s p.x p.y p.R := by
    rw [← tangent h,d₁,d₁]
    ring
  have j : B p.c p.s p.R * shiftY p.c p.s p.R = shiftX p.c p.s p.R := by
    rw [shiftX,shiftY,Y_compl h,X_compl,X,Y,B]
    field_simp
    rw [div_self (by linarith only [v₀])]
  rw [m,sub_div,mul_div_assoc,b,j,loss,drift,mass]
  field_simp

variable {ι : Type*} {l : Filter ι} {p : ι → Data} {C S R θ L : ℝ}

theorem Contact.horizontal (g : Contact l p C S R θ L) :
    Tendsto (fun n => ((p n).x-X (p n).R)/(p n).loss) l (𝓝 (shiftX C S R)) := by
  have hx : Tendsto (fun n => X (p n).R) l (𝓝 (X R)) :=
    (g.hr.pow 2).div ((g.hr.pow 2).const_add 1) (den_pos _).ne'
  have b := (hx.mul (hx.const_sub 1)).div (q_limit g.interior g.hc g.hs g.hr)
    (q_pos g.interior).ne'
  have w := b.sub (g.shape.drift.mul g.shape.vanishes)
  rw [zero_mul,sub_zero] at w
  exact w.congr' (Eventually.of_forall fun n => (p n).exact_shift.1.symm)

theorem Contact.vertical (g : Contact l p C S R θ L) :
    Tendsto (fun n => (Y (p n).c (p n).s (p n).R-(p n).y)/(p n).loss) l
      (𝓝 (shiftY C S R)) := by
  have hy := Y_limit g.hc g.hs g.hr
  have b := (((B_limit g.interior g.hc g.hs g.hr).mul hy).mul (hy.const_sub 1)).div
    (q_limit g.interior g.hc g.hs g.hr) (q_pos g.interior).ne'
  exact b.congr' (Eventually.of_forall fun n => (p n).exact_shift.2.symm)

theorem Contact.hx (g : Contact l p C S R θ L) :
    Tendsto (fun n => (p n).x) l (𝓝 (X R)) := by
  have h : Tendsto (fun n => X (p n).R) l (𝓝 (X R)) :=
    (g.hr.pow 2).div ((g.hr.pow 2).const_add 1) (den_pos _).ne'
  have u := (g.horizontal.mul g.loss).add h
  rw [mul_zero,zero_add] at u
  apply u.congr'
  filter_upwards with n
  change ((p n).x-X (p n).R)/(p n).loss*(p n).loss+X (p n).R = _
  rw [div_mul_cancel₀ _ (p n).loss_pos.ne',sub_add_cancel]

end SaddleResponse

