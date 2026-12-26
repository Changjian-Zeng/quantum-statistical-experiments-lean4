import QuantumCommon.GapPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Separation of complex phases on a finite mesh. -/
namespace QuantumCommon
open Real

private theorem gap_sin_lb {x : ℝ} (hx : |x| ≤ 1) :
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

private theorem gap_phase_lb {a b : ℝ} (h : |a - b| ≤ 1) :
    |a - b| / 2 ≤ ‖gapPhase a - gapPhase b‖ := by
  have he : gapPhase a - gapPhase b = (gapPhase (a - b) - 1) * gapPhase b := by
    rw [sub_mul, one_mul]
    unfold gapPhase
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
  rw [he, norm_mul, phase_norm, mul_one]
  refine (gap_sin_lb h).trans ?_
  have hi : (gapPhase (a - b) - 1).im = sin (a - b) := by
    simp [gapPhase, Complex.exp_im]
  exact hi ▸ Complex.abs_im_le_norm (gapPhase (a - b) - 1)

private theorem gap_integer_sq (a b : ℕ) :
    |(a : ℝ) - b| ≤ |(a : ℝ) - b| ^ 2 := by
  rcases lt_trichotomy a b with h | h | h
  · have h' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith : (a : ℝ) - b ≤ 0)]
    nlinarith
  · simp [h]
  · have h' : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith : 0 ≤ (a : ℝ) - b)]
    nlinarith

/-- The sample mesh is small enough to avoid wrapping around the unit circle
and large enough to obtain exponential decay in the index difference. -/
theorem gap_chord {u v c H : ℝ} (hd : u ≠ v) (hc : 0 < c) (hH : 0 ≤ H)
    {N n : ℕ} (hN : 0 < N)
    (hn : 4 * ((N : ℝ) * (H + |u - v|)) ^ 2 ≤ (n : ℝ) * c * |u - v| ^ 2)
    (a : ℕ) (ha : a ∈ Finset.range N) (b : ℕ) (hb : b ∈ Finset.range N) :
    let t := ((a : ℝ) - b) * (1 / ((N : ℝ) * (H + |u - v|)))
    exp (-(n : ℝ) * (c * ‖gapPhase (t * u) - gapPhase (t * v)‖ ^ 2)) ≤
      exp (-|(a : ℝ) - b|) := by
  let D := (N : ℝ) * (H + |u - v|)
  have hd' := abs_pos.mpr (sub_ne_zero.mpr hd)
  have hp : 0 < D := mul_pos (by exact_mod_cast hN) (by positivity)
  have ha' : (a : ℝ) < N := by exact_mod_cast Finset.mem_range.mp ha
  have hb' : (b : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hb
  have hdiff : |(a : ℝ) - b| ≤ N := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  let t := ((a : ℝ) - b) * (1 / D)
  have ht : |t * u - t * v| = |(a : ℝ) - b| * |u - v| / D := by
    unfold t
    rw [← mul_sub, abs_mul, abs_mul, abs_div, abs_of_pos hp, abs_one]
    ring
  have hsmall : |t * u - t * v| ≤ 1 := by
    rw [ht, div_le_iff₀ hp, one_mul]
    exact mul_le_mul hdiff (le_add_of_nonneg_left hH) (abs_nonneg _) (Nat.cast_nonneg _)
  have hl := gap_phase_lb hsmall
  rw [ht] at hl
  dsimp only
  rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, ← mul_assoc]
  calc
    _ ≤ |(a : ℝ) - b| ^ 2 := gap_integer_sq a b
    _ ≤ (n : ℝ) * c * (|(a : ℝ) - b| * |u - v| / D / 2) ^ 2 := by
      apply (mul_le_mul_iff_left₀ (show 0 < 4 * D ^ 2 by positivity)).mp
      calc
        _ ≤ |(a : ℝ) - b| ^ 2 * ((n : ℝ) * c * |u - v| ^ 2) :=
          mul_le_mul_of_nonneg_left hn (sq_nonneg _)
        _ = _ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2)
      (mul_nonneg (Nat.cast_nonneg _) hc.le)

end QuantumCommon
