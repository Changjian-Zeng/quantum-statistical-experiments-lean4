import AngleContact

noncomputable section
namespace AngleSaddle
open Real AngleContact

def k (c s r : ℝ) := s*c*v r
def drop (a u : ℝ) := a*(1-u)^2/u
def radical (z : ℝ) := (√(4+z^2)-z)/2
def ratio (a d : ℝ) := (radical √(d/a))^2

variable {c s r a d u z : ℝ}

theorem k_pos (h : Interior c s r) : 0 < k c s r :=
  mul_pos (mul_pos h.right h.left) (v_pos h.radius)

theorem radical_pos (z : ℝ) : 0 < radical z := by
  have g : z < √(4+z^2) := by
    have nn := sqrt_nonneg (4+z^2)
    have e := sq_sqrt (show 0 ≤ 4+z^2 by positivity)
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (nn.trans hn) nn)]
  exact div_pos (sub_pos.mpr g) (by norm_num)

theorem radical_eq (z : ℝ) : 1 - radical z ^ 2 = z * radical z := by
  unfold radical
  linear_combination (-1/4) * sq_sqrt (show 0 ≤ 4+z^2 by positivity)

theorem radical_lt_one (hz : 0 < z) : radical z < 1 := by
  nlinarith only [radical_eq z,mul_pos hz (radical_pos z),sq_nonneg (1-radical z)]

theorem ratio_pos (a d : ℝ) : 0 < ratio a d := pow_pos (radical_pos _) 2

theorem ratio_lt_one (ha : 0 < a) (hd : 0 < d) : ratio a d < 1 := by
  rw [← sub_pos,ratio,radical_eq]
  exact mul_pos (sqrt_pos.mpr (div_pos hd ha)) (radical_pos _)

theorem drop_ratio (ha : 0 < a) (hd : 0 ≤ d) : drop a (ratio a d) = d := by
  rw [drop,ratio,radical_eq,mul_pow,sq_sqrt (div_nonneg hd ha.le)]
  have hp := radical_pos √(d/a)
  field_simp

theorem drop_pos (ha : 0 < a) (hu : 0 < u) (hu' : u < 1) : 0 < drop a u :=
  div_pos (mul_pos ha (pow_pos (sub_pos.mpr hu') 2)) hu

theorem drop_injective {b : ℝ} (ha : 0 < a) (hu : 0 < u) (hu' : u < 1)
    (hb : 0 < b) (hb' : b < 1) (e : drop a u = drop a b) : u = b := by
  rw [drop,drop,div_eq_div_iff hu.ne' hb.ne'] at e
  have g : a*(1-u*b)*(b-u) = 0 := by linear_combination e
  have t := (mul_lt_of_lt_one_right hu hb').trans hu'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (mul_pos ha (sub_pos.mpr t)).ne')).symm

theorem ratio_unique (ha : 0 < a) (hu : 0 < u) (hu' : u < 1) (e : drop a u = d) :
    u = ratio a d := by
  have hd : 0 < d := e ▸ drop_pos ha hu hu'
  exact drop_injective ha hu hu' (ratio_pos a d) (ratio_lt_one ha hd)
    (e.trans (drop_ratio ha hd.le).symm)

theorem inside (h : Interior c s r) (hu : 0 < u) (hu' : u < 1) : Interior c s (r*u) := by
  refine ⟨h.left,h.right,h.unit,mul_pos h.radius hu,?_⟩
  rw [← mul_assoc]
  exact (mul_lt_of_lt_one_right (mul_pos h.left h.radius) hu').trans h.inside

end AngleSaddle