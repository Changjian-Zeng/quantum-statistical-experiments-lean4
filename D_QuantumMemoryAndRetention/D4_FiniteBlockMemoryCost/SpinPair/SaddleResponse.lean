import AngleDirectional

noncomputable section
namespace SaddleResponse
open Real AngleContact AngleCubic AngleQuartic Filter Topology Set
open Complex (I)
set_option maxHeartbeats 1650000

structure Data where
  c : ℝ
  s : ℝ
  R : ℝ
  H : ℝ
  x : ℝ
  y : ℝ
  t : ℝ
  inside : Interior c s R
  large : 0 < H
  range : y ∈ Icc (0:ℝ) 1
  pos : 0 < t
  scale : H*d₂ c s y R*t^2 = 1

def Data.mass (p : Data) := p.H*p.t^3
def Data.drift (p : Data) := p.H*d₁ p.c p.s p.x p.y p.R*p.t
def Data.third (p : Data) := d₃ p.c p.s p.y p.R
def Data.exponent (p : Data) (v : ℝ) := delta p.c p.s p.R p.H p.x p.y (p.t*v)
def normal (u v : ℝ) : ℂ := ((-(v^2)/2:ℝ):ℂ) + ((u*v:ℝ):ℂ)*I
def cubic (b v : ℝ) : ℂ := ((-(b*v^3)/6:ℝ):ℂ)*I
def Data.step (p : Data) (v : ℝ) : ℂ := (p.exponent v - normal p.drift v)/(p.mass:ℂ)
def Data.response (p : Data) (v : ℝ) : ℂ :=
  (Complex.exp (p.exponent v) - Complex.exp (normal p.drift v))/(p.mass:ℂ)

structure Regular (p : Data) (L : ℝ) : Prop where
  left : p.s*p.R/p.c ≤ L
  right : p.c*p.R/(p.s-p.c*p.R) ≤ L

theorem Data.mass_pos (p : Data) : 0 < p.mass := mul_pos p.large (pow_pos p.pos _)

theorem Data.scale_eq (p : Data) : p.t / p.mass = d₂ p.c p.s p.y p.R := by
  rw [div_eq_iff p.mass_pos.ne',mass]
  linear_combination -p.t * p.scale

theorem step_bound {p : Data} {L v : ℝ} (h : Regular p L) (ht : |p.t*v| ≤ π/4) :
    ‖p.step v - cubic p.third v‖ ≤ errorBound L * p.t * v^4 := by
  have k := scaled_bound p.inside p.large p.range.1 p.range.2 h.left h.right ht p.x
  have e : p.step v - cubic p.third v =
      (p.exponent v - leading (p.drift*v) ((p.H*d₂ p.c p.s p.y p.R*p.t^2)*v^2)
        ((p.H*d₃ p.c p.s p.y p.R*p.t^3)*v^3))/(p.mass:ℂ) := by
    have b : (p.mass:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.mass_pos.ne'
    rw [p.scale,Data.step,div_sub' b]
    congr 1
    unfold leading normal cubic Data.third Data.mass
    push_cast
    ring
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.mass_pos]
  apply (div_le_div_of_nonneg_right k p.mass_pos.le).trans_eq
  have hu := p.pos
  have hp := p.large
  unfold Data.mass
  field_simp

theorem exp_diff {a b : ℂ} {E : ℝ} (ha : ‖Complex.exp a‖ ≤ E) (hb : ‖Complex.exp b‖ ≤ E) :
    ‖Complex.exp a-Complex.exp b‖ ≤ 2*‖a-b‖*E := by
  have hp := (norm_nonneg _).trans hb
  by_cases h : ‖a-b‖ ≤ 1
  · rw [show Complex.exp a-Complex.exp b = (Complex.exp (a-b)-1)*Complex.exp b by
      rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel],norm_mul]
    exact mul_le_mul (Complex.norm_exp_sub_one_le h) hb (norm_nonneg _) (by positivity)
  exact (norm_sub_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right (not_le.mp h).le hp])

theorem normal_bound (u v : ℝ) : ‖Complex.exp (normal u v)‖ ≤ AngleVertical.majorant v := by
  simp only [Complex.norm_exp,normal,Complex.add_re,Complex.ofReal_re,
    Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,AngleVertical.majorant,exp_le_exp]
  have b : 2/π^2 ≤ (1:ℝ)/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three]
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg v)]

theorem response_bound {p : Data} {L v : ℝ} (h : Regular p L)
    (hL : 0 < L) (ht : |p.t*v| ≤ π/4) (hu : p.t ≤ 1) :
    ‖p.response v‖ ≤ 2*(|p.third| *|v|^3/6 + errorBound L*v^4)*AngleVertical.majorant v := by
  have b := AngleMoment.norm_scaled p.inside p.large p.range.1 p.range.2
    p.scale.ge (ht.trans_lt (by linarith [pi_pos])) p.x
  have u := exp_diff b (normal_bound p.drift v)
  have a := norm_le_norm_sub_add (p.step v) (cubic p.third v)
  have k : ‖cubic p.third v‖ = |p.third| *|v|^3/6 := by
    rw [cubic,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_div,abs_neg,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
  have v₀ : ‖p.step v‖ ≤ |p.third| *|v|^3/6 + errorBound L*v^4 := by
    rw [k] at a
    have t := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (errorBound_pos hL).le hu) (show 0 ≤ v^4 by positivity)
    exact a.trans (by linarith only [t,step_bound h ht])
  have m : 0 ≤ AngleVertical.majorant v := (norm_nonneg _).trans b
  unfold Data.step at v₀
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.mass_pos] at v₀
  rw [Data.response,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.mass_pos]
  apply (div_le_div_of_nonneg_right u p.mass_pos.le).trans
  rw [mul_div_right_comm,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v₀ (by norm_num)) m

end SaddleResponse

