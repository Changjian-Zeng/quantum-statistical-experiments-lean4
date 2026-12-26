import TurningBound
import AngleArc

noncomputable section
namespace AngleTurning
open Real AngleContact AngleSaddle AngleScale AngleCircle AngleArc

variable {c s r y a L C ρ : ℝ} {N j : ℕ}

theorem curve_eq (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y) :
    curve c s r N j = (N:ℝ)*d₂ c s y r := by
  rw [curve,Nat.cast_sub hj,hyj,d₂,P_eq h,Q_eq h,bend,bend,sub_eq_add_neg]
  ring

theorem curve_fraction (h : Interior c s r) (hj : j ≤ N) (hn : 0 < N) :
    curve c s r N j = (N:ℝ)*d₂ c s ((j:ℝ)/N) r :=
  curve_eq h hj (mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity)).symm

theorem curve_saddle (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y)
    (hy : y < Y c s r) :
    curve c s (r*scale c s r y) N j = (N:ℝ)*D c s r (scale c s r y) := by
  have a := scale_pos c s r y
  have b := scale_lt_one h hy
  have d : d₁ c s (X r) y (r*scale c s r y) = 0 := stationary h hy
  rw [curve_eq (inside h a b) hj hyj,moved_curvature h a b d]

theorem saddle_curve_lower (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y)
    (hy : y < Y c s r) (hδ : Y c s r-y ≤ k c s r/(4*(1+beta c s r)^2)) :
    (N:ℝ)*√(q c s r*B c s r*(Y c s r-y)) ≤ curve c s (r*scale c s r y) N j := by
  rw [curve_saddle h hj hyj hy]
  exact mul_le_mul_of_nonneg_left (saddle_bounds h hy hδ).2.2.1 (by positivity)

theorem saddle_curve_scale (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y)
    (hl : 0 < L) (hn : L^3 = N) (ha : 0 < a) (hd : (a/L)^2 ≤ Y c s r-y)
    (hδ : Y c s r-y ≤ k c s r/(4*(1+beta c s r)^2)) :
    a*√(q c s r*B c s r)*L^2 ≤ curve c s (r*scale c s r y) N j := by
  have hy := sub_pos.mp ((pow_pos (div_pos ha hl) 2).trans_le hd)
  have b := mul_pos (q_pos h) (B_pos h)
  have g := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd b.le)
  rw [sqrt_mul b.le,sqrt_sq (div_pos ha hl).le] at g
  apply le_trans _ (saddle_curve_lower h hj hyj hy hδ)
  rw [← hn]
  apply le_trans _ (mul_le_mul_of_nonneg_left g (pow_pos hl 3).le)
  apply le_of_eq
  field_simp

theorem turning_curve_error (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y)
    (hl : 0 < L) (hn : L^3 = N) (hp : 0 < ρ) (ht : 2*ρ ≤ L)
    (hc : 0 ≤ C) (hy : -C*(ρ/L)^2 ≤ Y c s r-y) :
    2*q c s r*ρ*L^2 - err c s r C*ρ^2*L ≤ curve c s (r*exp (-(ρ/L))) N j := by
  have a := div_pos hp hl
  have b : ρ/L ≤ 1/2 := (div_le_iff₀ hl).mpr (by linarith only [ht])
  rw [curve_eq (inside h (exp_pos _) (shift_lt a)) hj hyj,← hn]
  apply le_trans _ (mul_le_mul_of_nonneg_left (shift_second h a b hc hy) (pow_pos hl 3).le)
  apply le_of_eq
  field_simp

theorem turning_curve_scale (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y)
    (hl : 0 < L) (hn : L^3 = N) (hp : 0 < ρ) (ht : 2*ρ ≤ L)
    (hc : 0 ≤ C) (hy : -C*(ρ/L)^2 ≤ Y c s r-y)
    (he : err c s r C*ρ ≤ q c s r*L) :
    q c s r*ρ*L^2 ≤ curve c s (r*exp (-(ρ/L))) N j := by
  linarith only [turning_curve_error h hj hyj hl hn hp ht hc hy,
    mul_le_mul_of_nonneg_right he (mul_pos hp hl).le]

end AngleTurning