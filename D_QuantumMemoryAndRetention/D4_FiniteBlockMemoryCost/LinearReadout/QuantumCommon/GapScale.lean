import QuantumCommon.GapPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Phase separation on a band of positive frequencies. -/
namespace QuantumCommon
open Real

private theorem scale_sin_lb {x : ℝ} (hx : |x| ≤ 1) :
    |x| / 2 ≤ |sin x| := by
  have h : 1 / 2 ≤ 2 / π :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
  have h' := Real.mul_le_sin (abs_nonneg x) (by linarith [Real.pi_gt_three])
  calc
    _ = 1 / 2 * |x| := by ring
    _ ≤ 2 / π * |x| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ ≤ sin |x| := h'
    _ ≤ _ := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
        exact le_abs_self _
      · rw [abs_of_nonpos h, Real.sin_neg]
        exact neg_le_abs _

private theorem scale_phase_lb {a b : ℝ} (h : |a - b| ≤ 1) :
    |a - b| / 2 ≤ ‖gapPhase a - gapPhase b‖ := by
  have he : gapPhase a - gapPhase b = (gapPhase (a - b) - 1) * gapPhase b := by
    rw [sub_mul, one_mul]
    unfold gapPhase
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
  rw [he, norm_mul, phase_norm, mul_one]
  refine (scale_sin_lb h).trans ?_
  have hi : (gapPhase (a - b) - 1).im = sin (a - b) := by
    simp [gapPhase, Complex.exp_im]
  exact hi ▸ Complex.abs_im_le_norm (gapPhase (a - b) - 1)

/-- Scale for the frequencies of the finite product. -/
def gapScale (k : ℕ) (d : ℝ) : ℝ :=
  1024 * (2 : ℝ)^k * ((k : ℝ) + 2) * (1 + d)

theorem gap_scale_pos (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : 0 < gapScale k d := by
  unfold gapScale
  positivity

theorem gap_scale_window {k m : ℕ} {e d : ℝ} (hm : 0 < m) (he : 0 < e) (hd : 0 ≤ d) :
    (2 : ℝ)^k * (e / ((m : ℝ) * gapScale k d)) * (8 * ((k : ℝ) + 2) * (m : ℝ) / e) ≤
      1 / 64 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    _ = 1 / (128 * (1 + d)) := by
      unfold gapScale
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

private theorem scale_band_bound (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    2 * (k : ℝ) * d ≤ gapScale k d := by
  have hpow : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 1024 * (1 : ℝ) * ((k : ℝ) + 2) * (1 + d) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd]
    _ ≤ gapScale k d := by
      unfold gapScale
      gcongr

theorem gap_scale_chord {k m r : ℕ} {a b e : ℝ} (hm : 0 < m) (he : 0 < e)
    (he' : e ≤ 1) (hr : m ≤ r) (hr' : r ≤ 2 * m * k) :
    let t := (r : ℝ) * (e / ((m : ℝ) * gapScale k |a - b|))
    e * |a - b| / (2 * gapScale k |a - b|) ≤ ‖gapPhase (t * a) - gapPhase (t * b)‖ := by
  let d := |a - b|
  have hd : 0 ≤ d := abs_nonneg _
  have hG := gap_scale_pos k hd
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr₀ : (m : ℝ) ≤ r := by exact_mod_cast hr
  have hr₁ : (r : ℝ) ≤ 2 * (m : ℝ) * k := by exact_mod_cast hr'
  let t := (r : ℝ) * (e / ((m : ℝ) * gapScale k d))
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : |t * a - t * b| = (r : ℝ) * e * d / ((m : ℝ) * gapScale k d) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg ht]
    change t * d = _
    unfold t
    ring
  have hsmall : |t * a - t * b| ≤ 1 := by
    rw [ht', div_le_one (mul_pos hm' hG)]
    calc
      _ ≤ 2 * (m : ℝ) * k * 1 * d := by gcongr
      _ = (m : ℝ) * (2 * k * d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scale_band_bound k hd) hm'.le
  refine le_trans ?_ (scale_phase_lb hsmall)
  rw [ht']
  calc
    _ = (m : ℝ) * e * d / ((m : ℝ) * gapScale k d) / 2 := by
      change e * d / (2 * gapScale k d) = _
      field_simp
    _ ≤ _ := by gcongr

end QuantumCommon
