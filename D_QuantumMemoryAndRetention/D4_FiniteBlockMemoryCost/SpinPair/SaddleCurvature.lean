import SaddleIdentity

noncomputable section
namespace AngleSaddle
open Real AngleContact

def D (c s r u : ℝ) := k c s r * B c s (r*u) * (1-u^2)/u

variable {c s r x y u : ℝ}

theorem gain (h : Interior c s r) :
    P c s r + Q c s r = B c s r * (1-alpha c s r+beta c s r) := by
  rw [← factors h,P,Q]
  ring

theorem radial_gain (h : Interior c s r) :
    1-alpha c s r+beta c s r = s*c*(1+r^2)/((c+s*r)*(s-c*r)) := by
  have p := h.plus
  have n := h.minus
  rw [alpha,beta]
  apply (eq_div_iff (mul_pos p n).ne').mpr
  rw [add_mul,sub_mul,← mul_assoc _ (c+s*r),← mul_assoc (s*r/(c+s*r)),
    div_mul_cancel₀ _ p.ne',mul_comm (c+s*r) (s-c*r),← mul_assoc (c*r/(s-c*r)),
    div_mul_cancel₀ _ n.ne']
  ring

theorem stationary_second (h : Interior c s r) (e : d₁ c s x y r = 0) :
    d₂ c s y r = (x-X r) * (1-alpha c s r+beta c s r) := by
  have t : B c s r * (Y c s r-y) = x-X r := by
    rw [← tangent h,d₁]
    unfold d₁ at e
    linarith
  rw [curvature h,gain h,← t]
  ring

theorem moved_curvature (h : Interior c s r) (hu : 0 < u) (hu' : u < 1)
    (e : d₁ c s (X r) y (r*u) = 0) : d₂ c s y (r*u) = D c s r u := by
  have a := inside h hu hu'
  rw [stationary_second a e,radial_gain a]
  unfold D k v B X
  have p := a.plus
  have n := a.minus
  have t := h.radius
  field_simp
  ring

theorem D_pos (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) : 0 < D c s r u := by
  have z : u^2 < 1 := by rw [sq]; exact (mul_lt_of_lt_one_right hu hu').trans hu'
  exact div_pos (mul_pos (mul_pos (k_pos h) (B_pos (inside h hu hu'))) (sub_pos.mpr z)) hu

theorem radical_sum (z : ℝ) : (1+radical z ^ 2)/radical z = √(4+z^2) := by
  apply (div_eq_iff (radical_pos z).ne').mpr
  have a : √(4+z^2) = 2*radical z + z := by rw [radical]; ring
  rw [a]
  linear_combination radical_eq z

theorem radical_ratio (z : ℝ) :
    (1-(radical z ^ 2)^2)/(radical z ^ 2) = z * √(4+z^2) := by
  rw [← radical_sum z]
  have hp := radical_pos z
  field_simp
  linear_combination (1+radical z ^ 2) * radical_eq z

theorem curvature_radical (h : Interior c s r) {d : ℝ} (hd : 0 ≤ d) :
    D c s r (ratio (k c s r) d) =
      k c s r * B c s (r*ratio (k c s r) d) * √(d/k c s r) * √(4+d/k c s r) := by
  have a := radical_ratio √(d/k c s r)
  rw [sq_sqrt (div_nonneg hd (k_pos h).le)] at a
  rw [D,ratio,mul_div_assoc, a]
  ring

end AngleSaddle