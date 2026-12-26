import TurningCircle

noncomputable section
namespace AngleTurning
open Real AngleContact AngleSaddle AngleScale AngleCircle AngleArc

variable {c s r y a L C ρ θ m : ℝ} {N j : ℕ}

theorem loss_lower (ha : 0 ≤ θ) (hb : θ ≤ π) : 2/π^2*θ^2 ≤ loss θ := by
  have e := cos_le_one_sub_mul_cos_sq (show |θ| ≤ π by rwa [abs_of_nonneg ha])
  rw [loss]
  linarith only [e]

theorem tail_bound (h : Interior c s r) (ha : 0 ≤ θ) (hb : θ ≤ π) (hm : 0 ≤ m)
    (hd : m ≤ curve c s r N j) (i : ℕ) :
    |arc c s r N i j π - arc c s r N i j θ| ≤
      center c s r N j * exp (-(m*(2/π^2*θ^2))) := by
  apply (arc_tail h.plus h.minus ha hb (hm.trans hd) i).trans
  apply mul_le_mul_of_nonneg_left _ (center_pos h.plus h.minus N j).le
  rw [exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul hd (loss_lower ha hb) (by positivity) (hm.trans hd)

theorem saddle_tail (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y)
    (hl : 0 < L) (hn : L^3 = N) (ha : 0 < a) (hd : (a/L)^2 ≤ Y c s r-y)
    (hδ : Y c s r-y ≤ k c s r/(4*(1+beta c s r)^2))
    (ht : 0 ≤ θ) (hb : θ ≤ π) (i : ℕ) :
    |arc c s (r*scale c s r y) N i j π - arc c s (r*scale c s r y) N i j θ| ≤
      center c s (r*scale c s r y) N j * exp (-(a*√(q c s r*B c s r)*L^2*(2/π^2*θ^2))) := by
  have hy := sub_pos.mp ((pow_pos (div_pos ha hl) 2).trans_le hd)
  exact tail_bound (inside h (scale_pos _ _ _ _) (scale_lt_one h hy)) ht hb
    (by positivity) (saddle_curve_scale h hj hyj hl hn ha hd hδ) i

theorem turning_tail (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y)
    (hl : 0 < L) (hn : L^3 = N) (hp : 0 < ρ) (ht : 2*ρ ≤ L)
    (hc : 0 ≤ C) (hy : -C*(ρ/L)^2 ≤ Y c s r-y)
    (he : err c s r C*ρ ≤ q c s r*L)
    (ha : 0 ≤ θ) (hb : θ ≤ π) (i : ℕ) :
    |arc c s (r*exp (-(ρ/L))) N i j π - arc c s (r*exp (-(ρ/L))) N i j θ| ≤
      center c s (r*exp (-(ρ/L))) N j * exp (-(q c s r*ρ*L^2*(2/π^2*θ^2))) := by
  have p := q_pos h
  exact tail_bound (inside h (exp_pos _) (shift_lt (div_pos hp hl))) ha hb
    (by positivity) (turning_curve_scale h hj hyj hl hn hp ht hc hy he) i

theorem saddle_gaussian (h : Interior c s r) (hj : j ≤ N) (hyj : (j:ℝ) = N*y)
    (hn : 0 < N) (hy : y < Y c s r) (v : ℝ)
    (hv : |v| ≤ π*√((N:ℝ)*D c s r (scale c s r y))) (i : ℕ) :
    ‖orbit c s (r*scale c s r y) N i j (v/√((N:ℝ)*D c s r (scale c s r y)))‖ ≤
      center c s (r*scale c s r y) N j * exp (-(2/π^2*v^2)) := by
  have e := inside h (scale_pos _ _ _ _) (scale_lt_one h hy)
  have p := D_pos h (scale_pos _ _ _ _) (scale_lt_one h hy)
  have m : 0 < (N:ℝ)*D c s r (scale c s r y) := by positivity
  have t := sqrt_pos.mpr m
  have a := cos_le_one_sub_mul_cos_sq
    (show |v/√((N:ℝ)*D c s r (scale c s r y))| ≤ π by
      rw [abs_div,abs_of_pos t,div_le_iff₀ t]
      exact hv)
  apply (circle_norm e.plus e.minus N i j _).trans
  apply mul_le_mul_of_nonneg_left _ (center_pos e.plus e.minus N j).le
  rw [curve_saddle h hj hyj hy,exp_le_exp,neg_le_neg_iff,loss]
  rw [div_pow,sq_sqrt m.le] at a
  have b := mul_le_mul_of_nonneg_left a m.le
  rw [mul_sub,← mul_assoc, mul_right_comm _ (2/π^2), mul_div_cancel₀ _ m.ne'] at b
  linarith only [b]

end AngleTurning