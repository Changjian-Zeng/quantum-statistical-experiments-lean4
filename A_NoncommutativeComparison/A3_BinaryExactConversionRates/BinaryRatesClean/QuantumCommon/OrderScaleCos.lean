import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A sufficient dimension for a prescribed positive shortfall from
the critical ray. The estimate is valid down to two dimensions. -/
namespace QuantumCommon
open Real
set_option maxHeartbeats 1400000
variable {D i j : ℕ} {r : ℝ}

theorem scale_cos_half (hD : 2 ≤ D) : 1/2 ≤ cos (π/((D:ℝ)+1)) := by
  have hu : (2:ℝ) ≤ D := by exact_mod_cast hD
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · linarith [Real.pi_pos]
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

theorem scale_cos_bounds (hD : 2 ≤ D) :
    0 < cos (π/((D:ℝ)+1)) ∧ cos (π/((D:ℝ)+1)) ≤ 1 :=
  ⟨lt_of_lt_of_le (by norm_num) (scale_cos_half hD),Real.cos_le_one _⟩

private theorem cos_quadratic (t : ℝ) : 1 - cos t ≤ t^2/2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (show |sin (t/2)| ≤ |t/2| from Real.abs_sin_le_abs) 2
  rw [sq_abs,sq_abs] at h
  have h' := Real.cos_two_mul' (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h'
  linarith only [h',h,Real.sin_sq_add_cos_sq (t/2)]

theorem scale_cos_log (hD : 2 ≤ D) :
    -16/((D:ℝ)+1)^2 ≤ log (cos (π/((D:ℝ)+1))) := by
  let t := π/((D:ℝ)+1)
  let u := cos t
  have hu : 1/2 ≤ u := scale_cos_half hD
  have hp : 0 < u := (scale_cos_bounds hD).1
  have h₁ := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₁
  have h₂ : u⁻¹ - 1 ≤ 2 * (1-u) := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show u ≤ 1 from Real.cos_le_one _))
      (sub_nonneg.mpr hu)]
  have h₃ : t^2 ≤ 16/((D:ℝ)+1)^2 := by
    unfold t
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_lt_four,Real.pi_pos]) (by positivity)
  change -16/((D:ℝ)+1)^2 ≤ log u
  have h₄ : 1 - u ≤ t^2/2 := cos_quadratic _
  rw [neg_div]
  linarith only [h₁,h₂,h₃,h₄]

theorem scale_cos_sufficient (hD : 2 ≤ D) (hgap : (j:ℝ) < r*i)
    (hsize : 80*(j:ℝ) ≤ (r*i-j)*((D:ℝ)+1)^2) :
    ((4/5:ℝ)^r)^i ≤ ((4/5:ℝ)*cos (π/((D:ℝ)+1)))^j := by
  have hp : (0:ℝ) < 4/5 := by norm_num
  have hcos := (scale_cos_bounds hD).1
  have ha : log (4/5) ≤ -(1/5) := by linarith only [log_le_sub_one_of_pos hp]
  have hb := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hgap.le)
  have hc := mul_le_mul_of_nonneg_left (scale_cos_log hD) (Nat.cast_nonneg j)
  have hd : 80*(j:ℝ)/((D:ℝ)+1)^2 ≤ r*i-j :=
    (div_le_iff₀ (by positivity : 0 < ((D:ℝ)+1)^2)).mpr hsize
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Real.log_rpow hp,Real.log_mul hp.ne' hcos.ne']
  rw [div_eq_mul_inv] at hc hd
  linarith only [hb,hc,hd]

end QuantumCommon
