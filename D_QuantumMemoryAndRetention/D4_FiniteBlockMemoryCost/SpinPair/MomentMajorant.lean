import AngleReal

noncomputable section
namespace AngleMoment
open Real Set Filter Topology MeasureTheory AngleContact AngleCubic AngleArc

def majorant (C : ℝ) (d : ℕ) (v : ℝ) :=
  |C| * ((1+|v|)^d * AngleVertical.majorant v)

theorem gaussian_power (n : ℕ) :
    Integrable (fun v => |v|^n * AngleVertical.majorant v) := by
  have h : (-1:ℝ) < n := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
  have g := (integrable_rpow_mul_exp_neg_mul_sq (show 0 < 2/π^2 by positivity) h).norm
  simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,
    abs_of_pos (Real.exp_pos _),AngleVertical.majorant] using g

theorem majorant_integrable (C : ℝ) (d : ℕ) : Integrable (majorant C d) := by
  have f (n : ℕ) : Integrable (fun v => (|v|^(d-n) * (d.choose n:ℝ)) *
      AngleVertical.majorant v) := by
    apply ((gaussian_power (d-n)).mul_const (d.choose n:ℝ)).congr
    exact Eventually.of_forall fun v => mul_right_comm _ _ _
  have g := integrable_finsetSum (Finset.range (d+1))
    (f := fun n v => (|v|^(d-n) * (d.choose n:ℝ)) * AngleVertical.majorant v)
    (fun n _ => f n)
  apply (g.const_mul |C|).congr
  exact Eventually.of_forall fun v => by simp [majorant,add_pow,Finset.sum_mul]

variable {c s R H x y u θ v : ℝ}

theorem norm_scaled (e : Interior c s R) (hh : 0 < H) (lo : 0 ≤ y) (up : y ≤ 1)
    (curv : 1 ≤ H*d₂ c s y R*u^2) (hv : |u*v| < π/2) (x : ℝ) :
    ‖Complex.exp (delta c s R H x y (u*v))‖ ≤ AngleVertical.majorant v := by
  have h := (pos_of_mul_pos_left (zero_lt_one.trans_le curv) (sq_nonneg _)).le
  have w := AngleTurning.loss_lower (abs_nonneg _) (show |u*v| ≤ π by linarith [Real.pi_pos])
  rw [sq_abs,loss,Real.cos_abs,mul_pow] at w
  apply (AngleReal.norm_delta e hh lo up hv x).trans
  rw [AngleVertical.majorant,Real.exp_le_exp,neg_mul,neg_le_neg_iff,loss]
  apply le_trans _ (mul_le_mul_of_nonneg_left w h)
  linarith only [mul_le_mul_of_nonneg_right curv (show 0 ≤ 2/π^2*v^2 by positivity)]

end AngleMoment