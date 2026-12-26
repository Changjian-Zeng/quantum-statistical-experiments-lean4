import QuantumCommon.Core

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder


theorem spin_interval {c s r h m j i : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hr : 0 < r) (hw : c*r ≤ s) (hi : i ≤ m)
    (he : c*s*((h-m)*r^2+m) ≤ (h*s^2-j-(s^2-c^2)*m)*r) :
    c*s*((h-i)*r^2+i) ≤ (h*s^2-j-(s^2-c^2)*i)*r := by
  linarith only [he, mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hw))
    (show 0 ≤ s*r+c by positivity)]

theorem spin_barrier_step {c s r h j i x y z : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (hy : 0 ≤ y)
    (he : c*s*((h-i)*r^2+i) ≤ (h*s^2-j-(s^2-c^2)*i)*r)
    (hx : r*(h-i+1)*x ≤ i*y)
    (hz : c*s*(i+1)*z = (h*s^2-j-(s^2-c^2)*i)*y - c*s*(h-i+1)*x) :
    r*(h-i)*y ≤ (i+1)*z := by
  apply le_of_mul_le_mul_left _ (show 0 < c*s*r by positivity)
  linarith only [mul_le_mul_of_nonneg_right he hy,
    mul_le_mul_of_nonneg_left hx (mul_pos hc hs).le,congrArg (fun u : ℝ => r*u) hz]

theorem spin_barrier_start {c s r h j x y : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hr : 0 < r) (hx : 0 ≤ x)
    (he : c*s*((h-0)*r^2+0) ≤ (h*s^2-j-(s^2-c^2)*0)*r)
    (hy : c*s*y = (h*s^2-j)*x) : r*h*x ≤ y := by
  apply le_of_mul_le_mul_left _ (show 0 < c*s*r by positivity)
  linarith only [mul_le_mul_of_nonneg_right he hx,congrArg (fun u : ℝ => r*u) hy]

end QuantumCommon
