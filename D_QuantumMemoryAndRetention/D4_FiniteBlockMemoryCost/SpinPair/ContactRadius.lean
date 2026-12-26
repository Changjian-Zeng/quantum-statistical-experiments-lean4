import Tables

noncomputable section
namespace AngleContact
open Real

structure Interior (c s r : ℝ) : Prop where
  left : 0 < c
  right : 0 < s
  unit : c^2+s^2 = 1
  radius : 0 < r
  inside : c*r < s

def X (r : ℝ) := r^2 / (1+r^2)
def Y (c s r : ℝ) := (s-c*r)^2 / (1+r^2)
def boundary (c s x : ℝ) := (s * √(1-x) - c * √x)^2
def v (r : ℝ) := r / (1+r^2)
def w (c s r : ℝ) := (c+s*r)*(s-c*r) / (1+r^2)
def B (c s r : ℝ) := r / ((c+s*r)*(s-c*r))
def q (c s r : ℝ) := s*c*v r*B c s r
def alpha (c s r : ℝ) := s*r / (c+s*r)
def beta (c s r : ℝ) := c*r / (s-c*r)

variable {c s r : ℝ}

theorem den_pos (r : ℝ) : 0 < 1+r^2 := by positivity

theorem Interior.plus (h : Interior c s r) : 0 < c+s*r :=
  add_pos h.left (mul_pos h.right h.radius)

theorem Interior.minus (h : Interior c s r) : 0 < s-c*r := sub_pos.mpr h.inside

theorem X_compl (r : ℝ) : 1-X r = 1 / (1+r^2) := by unfold X; field_simp; ring

theorem Y_compl (h : Interior c s r) : 1-Y c s r = (c+s*r)^2 / (1+r^2) := by
  unfold Y
  field_simp
  linear_combination -(1+r^2) * h.unit

theorem X_range (hr : 0 < r) : 0 < X r ∧ X r < 1 := by
  constructor
  · unfold X; positivity
  rw [← sub_pos,X_compl]
  positivity

theorem Y_range (h : Interior c s r) : 0 < Y c s r ∧ Y c s r < 1 := by
  constructor
  · exact div_pos (pow_pos h.minus 2) (den_pos r)
  rw [← sub_pos,Y_compl h]
  exact div_pos (pow_pos h.plus 2) (den_pos r)

theorem v_pos (hr : 0 < r) : 0 < v r := div_pos hr (den_pos r)

theorem w_pos (h : Interior c s r) : 0 < w c s r :=
  div_pos (mul_pos h.plus h.minus) (den_pos r)

theorem B_pos (h : Interior c s r) : 0 < B c s r :=
  div_pos h.radius (mul_pos h.plus h.minus)

theorem q_pos (h : Interior c s r) : 0 < q c s r :=
  mul_pos (mul_pos (mul_pos h.right h.left) (v_pos h.radius)) (B_pos h)

theorem sqrt_X (hr : 0 < r) : √(X r) = r / √(1+r^2) := by
  rw [X,sqrt_div (sq_nonneg _),sqrt_sq hr.le]

theorem sqrt_X_compl (r : ℝ) : √(1-X r) = 1 / √(1+r^2) := by
  rw [X_compl,sqrt_div zero_le_one,sqrt_one]

theorem boundary_X (h : Interior c s r) : boundary c s (X r) = Y c s r := by
  rw [boundary,sqrt_X h.radius,sqrt_X_compl,← mul_div_assoc,← mul_div_assoc,
    ← sub_div,div_pow,sq_sqrt (den_pos r).le,mul_one,Y]

theorem v_eq (hr : 0 < r) : √(X r * (1 - X r)) = v r := by
  rw [sqrt_mul (X_range hr).1.le,sqrt_X hr,sqrt_X_compl,div_mul_div_comm,
    mul_self_sqrt (den_pos r).le,mul_one,v]

theorem w_eq (h : Interior c s r) : √(Y c s r * (1 - Y c s r)) = w c s r := by
  rw [sqrt_mul (Y_range h).1.le,Y_compl h,Y,sqrt_div (sq_nonneg _),
    sqrt_div (sq_nonneg _),sqrt_sq h.minus.le,sqrt_sq h.plus.le,div_mul_div_comm,
    mul_self_sqrt (den_pos r).le,mul_comm (s-c*r),w]

theorem B_eq (h : Interior c s r) :
    √(X r * (1 - X r)) / √(boundary c s (X r) * (1 - boundary c s (X r))) = B c s r := by
  rw [boundary_X h,v_eq h.radius,w_eq h]
  unfold B v w
  have p := h.plus
  have n := h.minus
  field_simp

theorem boundary_deriv (h : Interior c s r) :
    HasDerivAt (boundary c s) (-1 / B c s r) (X r) := by
  obtain ⟨l,u⟩ := X_range h.radius
  have a := ((hasDerivAt_id' (X r)).const_sub 1).sqrt (sub_pos.mpr u).ne'
  have b := (hasDerivAt_id' (X r)).sqrt l.ne'
  convert! ((a.const_mul s).sub (b.const_mul c)).pow 2 using 1
  norm_num
  rw [sqrt_X_compl,sqrt_X h.radius,B]
  have hr := h.radius
  have hn := h.minus
  have hp := h.plus
  have hd := Real.sqrt_pos.mpr (den_pos r)
  field_simp
  ring

end AngleContact
