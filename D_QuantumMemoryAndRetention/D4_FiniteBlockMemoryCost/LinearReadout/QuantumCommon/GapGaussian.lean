import QuantumCommon.GapPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exponential decay over a finite range of integer frequencies. -/
namespace QuantumCommon
open Real

private theorem gaussian_sin_lb {x : ℝ} (hx : |x| ≤ 1) :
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

private theorem gaussian_phase_lb {a b : ℝ} (h : |a - b| ≤ 1) :
    |a - b| / 2 ≤ ‖gapPhase a - gapPhase b‖ := by
  have he : gapPhase a - gapPhase b = (gapPhase (a - b) - 1) * gapPhase b := by
    rw [sub_mul, one_mul]
    unfold gapPhase
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
  rw [he, norm_mul, phase_norm, mul_one]
  refine (gaussian_sin_lb h).trans ?_
  have hi : (gapPhase (a - b) - 1).im = sin (a - b) := by
    simp [gapPhase, Complex.exp_im]
  exact hi ▸ Complex.abs_im_le_norm (gapPhase (a - b) - 1)

theorem gap_gaussian {n N p M : ℕ} {u v c e : ℝ} (hu : u ≠ v) (hc : 0 < c)
    (he : 0 < e) (he' : e ≤ 1) (hm : 0 < M) (hN : 0 < N) (hp : p = 8*M)
    (hn : 64*((N:ℝ)*((16*(M:ℝ)/e)*(1+|u-v|)))^2 ≤ (n:ℝ)*c*|u-v|^2*M)
    (r : ℤ) (hl : (M:ℤ) ≤ |r|) (hh : |r| ≤ ((p*N:ℕ):ℤ)) :
    let t := -(r:ℝ) * (1/((N:ℝ)*((16*(M:ℝ)/e)*(1+|u-v|))))
    Real.exp (-(n:ℝ) * (c * ‖gapPhase (t*u) - gapPhase (t*v)‖^2)) ≤
      Real.exp (-(16*|(r:ℝ)|)) := by
  have hd := abs_pos.mpr (sub_ne_zero.mpr hu)
  let D := (N:ℝ)*((16*(M:ℝ)/e)*(1+|u-v|))
  have hD : 0 < D := by unfold D; positivity
  have hl' : (M:ℝ) ≤ |(r:ℝ)| := by exact_mod_cast hl
  have hh' : |(r:ℝ)| ≤ (p:ℝ)*N := by exact_mod_cast hh
  have hpm : (p:ℝ) ≤ 16*(M:ℝ)/e := by
    rw [le_div_iff₀ he]
    calc
      _ ≤ (p:ℝ) * 1 := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)
      _ ≤ _ := by rw [hp]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) M]
  let t := -(r:ℝ) * (1/D)
  have ht : |t*u - t*v| = |(r:ℝ)| * |u-v| / D := by
    unfold t
    rw [← mul_sub, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hD, abs_one]
    ring
  have hsmall : |t*u - t*v| ≤ 1 := by
    rw [ht, div_le_one hD]
    calc
      _ ≤ ((p:ℝ)*N)*|u-v| := mul_le_mul_of_nonneg_right hh' hd.le
      _ = (N:ℝ)*((p:ℝ)*|u-v|) := by ring
      _ ≤ D := mul_le_mul_of_nonneg_left
        (mul_le_mul hpm (le_add_of_nonneg_left zero_le_one) hd.le (by positivity))
        (Nat.cast_nonneg _)
  have hc' := gaussian_phase_lb hsmall
  rw [ht] at hc'
  dsimp only
  rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, ← mul_assoc]
  calc
    _ ≤ (n:ℝ) * c * (|(r:ℝ)| * |u-v| / D / 2)^2 := by
      apply (mul_le_mul_iff_left₀ (show 0 < 4 * D ^ 2 by positivity)).mp
      calc
        _ = |(r:ℝ)| * (64 * D^2) := by ring
        _ ≤ |(r:ℝ)| * ((n:ℝ)*c*|u-v|^2*M) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
        _ ≤ |(r:ℝ)| * ((n:ℝ)*c*|u-v|^2*|(r:ℝ)|) := by gcongr
        _ = _ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc' 2)
      (mul_nonneg (Nat.cast_nonneg _) hc.le)

end QuantumCommon
