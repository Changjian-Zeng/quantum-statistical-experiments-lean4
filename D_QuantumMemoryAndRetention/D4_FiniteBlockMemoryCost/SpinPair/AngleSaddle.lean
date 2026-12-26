import SaddleCurvature

noncomputable section
namespace AngleSaddle
open Real AngleContact

def scale (c s r y : ℝ) := ratio (k c s r) (Y c s r-y)
def step (c s r y : ℝ) := -log (scale c s r y)
def location (c s r y : ℝ) := log r - step c s r y

variable {c s r y l : ℝ}

theorem scale_pos (c s r y : ℝ) : 0 < scale c s r y := ratio_pos _ _

theorem scale_lt_one (h : Interior c s r) (hy : y < Y c s r) : scale c s r y < 1 :=
  ratio_lt_one (k_pos h) (sub_pos.mpr hy)

theorem scale_eq (h : Interior c s r) (hy : y < Y c s r) :
    k c s r * (1-scale c s r y)^2 / scale c s r y = Y c s r-y :=
  drop_ratio (k_pos h) (sub_pos.mpr hy).le

theorem step_pos (h : Interior c s r) (hy : y < Y c s r) : 0 < step c s r y :=
  neg_pos.mpr (log_neg (scale_pos _ _ _ _) (scale_lt_one h hy))

theorem reciprocal (z : ℝ) : (radical z)⁻¹ = (√(4+z^2)+z)/2 := by
  rw [inv_eq_one_div]
  apply (div_eq_iff (radical_pos z).ne').mpr
  rw [radical]
  linear_combination (-1/4) * sq_sqrt (show 0 ≤ 4+z^2 by positivity)

theorem step_radical (h : Interior c s r) (hy : y < Y c s r) :
    step c s r y = 2*log ((√(4+(Y c s r-y)/k c s r)+√((Y c s r-y)/k c s r))/2) := by
  have a := reciprocal √((Y c s r-y)/k c s r)
  rw [sq_sqrt (div_nonneg (sub_pos.mpr hy).le (k_pos h).le)] at a
  rw [← a,log_inv,step,scale,ratio,log_pow]
  norm_num

theorem location_lt (h : Interior c s r) (hy : y < Y c s r) : location c s r y < log r :=
  sub_lt_self _ (step_pos h hy)

theorem location_exp (h : Interior c s r) (y : ℝ) :
    exp (location c s r y) = r * scale c s r y := by
  rw [location,step,sub_neg_eq_add,exp_add,exp_log h.radius,exp_log (scale_pos _ _ _ _)]

theorem at_saddle (h : Interior c s r) (hy : y < Y c s r) :
    location c s r y < log r ∧
    Interior c s (exp (location c s r y)) ∧
    HasDerivAt (phase c s (X r) y) 0 (location c s r y) ∧
    HasDerivAt (deriv (phase c s (X r) y)) (D c s r (scale c s r y)) (location c s r y) ∧
    HasDerivAt (normalized c s (X r) y) 0 (location c s r y) ∧
    HasDerivAt (deriv (normalized c s (X r) y)) (D c s r (scale c s r y)) (location c s r y) ∧
    0 < D c s r (scale c s r y) := by
  have t := scale_pos c s r y
  have u := scale_lt_one h hy
  have i : Interior c s (exp (location c s r y)) := by
    rw [location_exp h]
    exact inside h t u
  have e : d₁ c s (X r) y (r * scale c s r y) = 0 := stationary h hy
  have f := moved_curvature h t u e
  have a := phase_first i (X r) y
  have b := phase_second i (X r) y
  have a' := normalized_first i (X r) y
  have b' := normalized_second i (X r) y
  rw [location_exp h,e] at a a'
  rw [location_exp h,f] at b b'
  exact ⟨location_lt h hy,i,a,b,a',b',D_pos h t u⟩

theorem unique_saddle (h : Interior c s r) (hl : l < log r)
    (e : deriv (phase c s (X r) y) l = 0) : y < Y c s r ∧ l = location c s r y := by
  have t := div_pos (exp_pos l) h.radius
  have u : exp l / r < 1 := by
    rw [div_lt_one h.radius]
    exact (exp_lt_exp.mpr hl).trans_eq (exp_log h.radius)
  have eq : r * (exp l / r) = exp l := by rw [mul_div_cancel₀ _ h.radius.ne']
  have i := inside h t u
  rw [eq] at i
  rw [(phase_first i (X r) y).deriv] at e
  have a : d₁ c s (X r) y (r * (exp l / r)) = 0 := by rwa [eq]
  have b := (stationary_iff h t u).mp a
  constructor
  · rw [← sub_pos,← b]
    exact drop_pos (k_pos h) t u
  apply exp_injective
  rw [location_exp h,scale,← stationary_unique h t u a,eq]

theorem saddle_iff (h : Interior c s r) :
    (l < log r ∧ deriv (phase c s (X r) y) l = 0) ↔ y < Y c s r ∧ l = location c s r y := by
  constructor
  · rintro ⟨hl,e⟩
    exact unique_saddle h hl e
  rintro ⟨hy,rfl⟩
  exact ⟨location_lt h hy,(at_saddle h hy).2.2.1.deriv⟩

end AngleSaddle