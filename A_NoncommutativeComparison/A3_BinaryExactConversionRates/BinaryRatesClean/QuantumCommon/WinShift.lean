import QuantumCommon.WinStep
import QuantumCommon.WinSlopeBound

noncomputable section
namespace QuantumCommon
open Real

variable {x y r L s t : ℝ}

def winAllowance (L r : ℝ) := log r * exp (-(L + log r))

def winOffset (L r s t : ℝ) := if t ≤ s then winAllowance L r else -winAllowance L r

theorem winShift_up (hx : 0 < x) (hl : |log x| ≤ L) (hr : 1 < r)
    (hs : s ∈ Set.Icc (-1:ℝ) 1) :
    winAllowance L r ≤ winSlope (r*x) s - winSlope x s := by
  have h := log_pos hr
  have hr' := zero_lt_one.trans hr
  have he : log (r*x) = log r + log x := log_mul hr'.ne' hx.ne'
  have hp := winStep_gain hx (mul_pos hr' hx) (by linarith)
    (show |log x| ≤ L + log r by linarith)
    (by rw [he,abs_le]; constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2]) hs
  rwa [he, add_sub_cancel_right] at hp

theorem winShift_down (hy : 0 < y) (hl : |log y| ≤ L) (hr : 1 < r)
    (hs : s ∈ Set.Icc (-1:ℝ) 1) :
    winAllowance L r ≤ winSlope y s - winSlope (y/r) s := by
  have h := log_pos hr
  have hr' := zero_lt_one.trans hr
  have he : log (y/r) = log y - log r := log_div hy.ne' hr'.ne'
  have hp := winStep_gain (div_pos hy hr') hy (by linarith)
    (show |log (y/r)| ≤ L + log r by
      rw [he,abs_le]; constructor <;> linarith [(abs_le.mp hl).1,(abs_le.mp hl).2])
    (by linarith) hs
  rwa [he,sub_sub_cancel] at hp

theorem winShift_left (hx : 0 < x) (hl : |log x| ≤ L) (hr : 1 < r)
    (hs : s ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (h : L^2 * exp L * |s-t| ≤ 2 * winAllowance L r) :
    winOffset L r s t + winSlope x t ≤ winSlope (r*x) s := by
  have he := winShift_up hx hl hr hs
  unfold winOffset
  split
  · next hts => linarith [winSlope_mono hx hts]
  · linarith [winSlope_lip hx hl hs ht]

theorem winShift_right (hy : 0 < y) (hl : |log y| ≤ L) (hr : 1 < r)
    (hs : s ∈ Set.Icc (-1:ℝ) 1) (ht : t ∈ Set.Icc (-1:ℝ) 1)
    (h : L^2 * exp L * |s-t| ≤ 2 * winAllowance L r) :
    winSlope (y/r) s ≤ winOffset L r s t + winSlope y t := by
  have he := winShift_down hy hl hr hs
  unfold winOffset
  split
  · have hp := winSlope_lip hy hl ht hs
    rw [abs_sub_comm] at hp
    linarith
  · next hts => linarith [winSlope_mono hy (le_of_not_ge hts)]

end QuantumCommon
