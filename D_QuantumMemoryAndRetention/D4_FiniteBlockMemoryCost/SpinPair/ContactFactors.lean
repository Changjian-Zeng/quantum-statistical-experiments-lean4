import ContactRadius

noncomputable section
namespace AngleContact

def P (c s r : ℝ) := alpha c s r * (1-alpha c s r)
def Q (c s r : ℝ) := beta c s r * (1+beta c s r)
def cubic (c s r : ℝ) := P c s r * (1-2*alpha c s r) + Q c s r * (1+2*beta c s r)
def d₁ (c s x y r : ℝ) := (1-y)*alpha c s r - y*beta c s r - x
def d₂ (c s y r : ℝ) := (1-y)*P c s r - y*Q c s r
def d₃ (c s y r : ℝ) :=
  (1-y)*P c s r*(1-2*alpha c s r) - y*Q c s r*(1+2*beta c s r)

variable {c s r : ℝ}

theorem factors (h : Interior c s r) : alpha c s r + beta c s r = B c s r := by
  have p := h.plus
  have n := h.minus
  unfold alpha beta B
  apply (eq_div_iff (mul_pos p n).ne').mpr
  rw [add_mul,← mul_assoc,div_mul_cancel₀ _ p.ne',mul_comm (c+s*r),← mul_assoc,
    div_mul_cancel₀ _ n.ne']
  linear_combination r * h.unit

theorem P_eq (h : Interior c s r) : P c s r = s*c*r / (c+s*r)^2 := by
  have p := h.plus
  unfold P alpha
  field_simp
  ring

theorem Q_eq (h : Interior c s r) : Q c s r = s*c*r / (s-c*r)^2 := by
  have n := h.minus
  unfold Q beta
  field_simp
  ring

theorem curvature_pos (h : Interior c s r) : 0 < P c s r + Q c s r := by
  rw [P_eq h,Q_eq h]
  have p := h.plus
  have n := h.minus
  have hr := h.radius
  have c0 := h.left
  have s0 := h.right
  positivity

theorem contact_left (h : Interior c s r) : (1-Y c s r)*P c s r = s*c*v r := by
  rw [Y_compl h,P_eq h,v]
  have p := h.plus
  field_simp

theorem contact_right (h : Interior c s r) : Y c s r*Q c s r = s*c*v r := by
  rw [Q_eq h,Y,v]
  have n := h.minus
  field_simp

theorem contact_stationary (h : Interior c s r) : d₁ c s (X r) (Y c s r) r = 0 := by
  rw [d₁,Y_compl h,Y,X,alpha,beta]
  have p := h.plus
  have n := h.minus
  field_simp
  linear_combination r^2 * h.unit

theorem contact_flat (h : Interior c s r) : d₂ c s (Y c s r) r = 0 := by
  rw [d₂,contact_left h,contact_right h,sub_self]

theorem contact_cubic (h : Interior c s r) : d₃ c s (Y c s r) r = -2*q c s r := by
  rw [d₃,contact_left h,contact_right h,q,← factors h]
  ring

theorem tangent (h : Interior c s r) (y : ℝ) :
    d₁ c s (X r) y r = B c s r * (Y c s r-y) := by
  rw [← factors h,d₁]
  have e := contact_stationary h
  unfold d₁ at e
  linarith only [e]

theorem curvature (h : Interior c s r) (y : ℝ) :
    d₂ c s y r = (P c s r + Q c s r) * (Y c s r-y) := by
  rw [d₂]
  have e := contact_flat h
  unfold d₂ at e
  linarith only [e]

theorem third_exact (h : Interior c s r) (y : ℝ) :
    d₃ c s y r = -2*q c s r + cubic c s r * (Y c s r-y) := by
  rw [← contact_cubic h,d₃,d₃,cubic]
  ring

end AngleContact
