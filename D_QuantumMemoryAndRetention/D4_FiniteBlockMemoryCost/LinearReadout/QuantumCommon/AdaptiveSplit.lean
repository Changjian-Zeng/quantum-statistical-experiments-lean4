import QuantumCommon.Core

/-! The two truncation errors share the same total. -/
namespace QuantumCommon

theorem adaptive_split {p q h x y a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : h * a + h * b = h^2) (ht : h^2 ≤ 2 * (x^2 + y^2))
    (ha : p < q → h * a ≤ 2 * x^2) (hb : q < p → h * b ≤ 2 * y^2) :
    q * (h * a) + p * (h * b) ≤ 2 * (q * x^2 + p * y^2) := by
  rcases lt_trichotomy p q with h₁|h₁|h₁
  · linarith only [mul_le_mul_of_nonneg_left ht hp, congrArg (fun t : ℝ => p*t) hm,
      mul_le_mul_of_nonneg_left (ha h₁) (sub_nonneg.mpr h₁.le)]
  · subst q
    linarith only [mul_le_mul_of_nonneg_left ht hp, congrArg (fun t : ℝ => p*t) hm]
  · linarith only [mul_le_mul_of_nonneg_left ht hq, congrArg (fun t : ℝ => q*t) hm,
      mul_le_mul_of_nonneg_left (hb h₁) (sub_nonneg.mpr h₁.le)]

theorem adaptive_split_complex {p q a b : ℝ} (D C : ℂ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : a + b = ‖D‖)
    (ha : p < q → ‖D‖ * a ≤ 2 * ‖C‖^2) (hb : q < p → ‖D‖ * b ≤ 2 * ‖D-C‖^2) :
    q * (‖D‖ * a) + p * (‖D‖ * b) ≤ 2 * (q * ‖C‖^2 + p * ‖D-C‖^2) := by
  apply adaptive_split hp hq _ _ ha hb
  · rw [← mul_add,hm,pow_two]
  · have hh : ‖D‖ ≤ ‖C‖ + ‖D-C‖ := by
      have e : C + (D-C) = D := by abel
      simpa only [e] using norm_add_le C (D-C)
    nlinarith [sq_nonneg (‖C‖ - ‖D-C‖),norm_nonneg D]

end QuantumCommon
