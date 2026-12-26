import QuantumCommon.BandMargins

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real

theorem arc_log {z p : ℝ} (hz : 0 < z) (hp : 0 < p) :
    (√z - √p)^2 + z - p ≤ z * log (z/p) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0 < √p / √z by positivity)) hz.le
  rw [log_div (by positivity) (by positivity), log_sqrt hp.le, log_sqrt hz.le] at h
  have hh : z * (√p / √z) = √z * √p := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    nlinarith [congrArg (fun t : ℝ => t * √p) (sq_sqrt hz.le)]
  rw [mul_sub, mul_sub, hh] at h
  rw [log_div hz.ne' hp.ne']
  nlinarith [sq_sqrt hz.le, sq_sqrt hp.le]

theorem arc_div {z p : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hp : 0 < p) (hp' : p < 1) :
    (z-p)^2 / 4 ≤ spinDiv z p := by
  have h₁ := arc_log hz hp
  have h₂ := arc_log (sub_pos.mpr hz') (sub_pos.mpr hp')
  have hu : √z + √p ≤ 2 := by
    have h₃ : √z ≤ 1 := by nlinarith [sq_sqrt hz.le]
    have h₄ : √p ≤ 1 := by nlinarith [sq_sqrt hp.le]
    linarith
  have H : (z-p)^2 ≤ (√z-√p)^2 * 4 := by
    have ht : (√z-√p)*(√z+√p) = z-p := by nlinarith [sq_sqrt hz.le,sq_sqrt hp.le]
    rw [← ht, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sqrt_nonneg p,sqrt_nonneg z]) (sq_nonneg _)
  unfold spinDiv
  linarith only [h₁,h₂,H,sq_nonneg (√(1-z)-√(1-p))]

def arcEnergy (p z u : ℝ) : ℝ := spinDiv z p + (1-2*z) * spinSlope p * u^2

theorem arc_energy_pos {z p u : ℝ} (hz : 0 < z) (hz' : z < 1/2)
    (hp : 0 < p) (hp' : p < 1/2) (hu : 0 < u) : 0 < arcEnergy p z u := by
  have hh := arc_div hz (by linarith) hp (by linarith)
  exact add_pos_of_nonneg_of_pos (le_trans (by positivity) hh)
    (mul_pos (mul_pos (by linarith) (spin_slope_pos hp hp')) (sq_pos_of_pos hu))

theorem arc_div_shift {z p r : ℝ} (hz : 0 < z) (hz' : z < 1)
    (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (hr' : r < 1) :
    spinDiv z p = spinDiv z r + log (1-r) - log (1-p) + z * (spinSlope p - spinSlope r) := by
  unfold spinDiv spinSlope
  simp only [log_div hz.ne' hp.ne', log_div hz.ne' hr.ne',
    log_div (sub_pos.mpr hz').ne' (sub_pos.mpr hp').ne',
    log_div (sub_pos.mpr hz').ne' (sub_pos.mpr hr').ne',
    log_div (sub_pos.mpr hp').ne' hp.ne', log_div (sub_pos.mpr hr').ne' hr.ne']
  ring

end QuantumCommon
