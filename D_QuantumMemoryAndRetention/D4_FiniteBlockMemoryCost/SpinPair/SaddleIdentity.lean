import SaddleRoot

noncomputable section
namespace AngleSaddle
open Real AngleContact

variable {c s r y u : ℝ}

theorem radial_first (h : Interior c s r) (x y : ℝ) :
    d₁ c s x y r = B c s r * (s*(s-c*r) - x*(c+s*r)*(s-c*r)/r - y) := by
  have p := h.plus
  have n := h.minus
  have t := h.radius
  have g : alpha c s r = B c s r * (s*(s-c*r)) := by
    unfold alpha B
    field_simp
    rw [mul_comm r c,mul_div_cancel_right₀ _ n.ne']
  have j : x = B c s r * (x*(c+s*r)*(s-c*r)/r) := by
    unfold B
    field_simp
    rw [mul_comm r s,mul_comm r c,mul_assoc,mul_div_cancel_right₀ _ (mul_pos p n).ne']
  rw [d₁,mul_sub,mul_sub,← g,← j,← factors h]
  ring

theorem radial_drop (h : Interior c s r) (hu : 0 < u) :
    s*(s-c*(r*u)) - X r*(c+s*(r*u))*(s-c*(r*u))/(r*u) = Y c s r - drop (k c s r) u := by
  unfold X Y k drop v
  have t := h.radius
  field_simp
  ring

theorem moved_first (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) (y : ℝ) :
    d₁ c s (X r) y (r*u) = B c s (r*u) * (Y c s r-y - drop (k c s r) u) := by
  rw [radial_first (inside h hu hu'),radial_drop h hu]
  ring

theorem stationary_iff (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) :
    d₁ c s (X r) y (r*u) = 0 ↔ drop (k c s r) u = Y c s r-y := by
  rw [moved_first h hu hu',mul_eq_zero,or_iff_right (B_pos (inside h hu hu')).ne',
    sub_eq_zero,eq_comm]

theorem stationary_unique (h : Interior c s r) (hu : 0 < u) (hu' : u < 1)
    (e : d₁ c s (X r) y (r*u) = 0) : u = ratio (k c s r) (Y c s r-y) :=
  ratio_unique (k_pos h) hu hu' ((stationary_iff h hu hu').mp e)

theorem stationary (h : Interior c s r) (hy : y < Y c s r) :
    d₁ c s (X r) y (r * ratio (k c s r) (Y c s r-y)) = 0 :=
  (stationary_iff h (ratio_pos _ _) (ratio_lt_one (k_pos h) (sub_pos.mpr hy))).mpr
    (drop_ratio (k_pos h) (sub_pos.mpr hy).le)

end AngleSaddle