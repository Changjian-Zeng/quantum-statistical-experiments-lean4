import QuantumCommon.OrderScaleCos
import Mathlib.Analysis.Real.Sqrt

/-! Rounding the dimension upward gives a dimension bound with the
same square-root dependence on the output length divided by the gap. -/
namespace QuantumCommon
open Real
variable {i j : ℕ} {r : ℝ}

theorem scale_cos_size (hj : 0 < j) (hgap : (j:ℝ) < r*i) (hle : r*i-(j:ℝ) ≤ 1) :
    ∃ D : ℕ, 2 ≤ D ∧ (D:ℝ) ≤ 12 * √((j:ℝ)/(r*i-j)) ∧
      ((4/5:ℝ)^r)^i ≤ ((4/5:ℝ)*cos (π/((D:ℝ)+1)))^j := by
  let δ := r*i-(j:ℝ)
  have hd : 0 < δ := sub_pos.mpr hgap
  let z := √((j:ℝ)/δ)
  have hz : z^2 = (j:ℝ)/δ := Real.sq_sqrt (by positivity)
  have hh : 1 ≤ (j:ℝ)/δ := (one_le_div hd).mpr
    (hle.trans (by exact_mod_cast hj : (1:ℝ) ≤ j))
  have h₁ : 1 ≤ z := Real.one_le_sqrt.mpr hh
  let D := ⌈9*z⌉₊ + 2
  have hD : 2 ≤ D := Nat.le_add_left _ _
  refine ⟨D,hD,?_,scale_cos_sufficient hD hgap ?_⟩
  · change ((⌈9*z⌉₊+2:ℕ):ℝ) ≤ 12*z
    push_cast
    linarith only [Nat.ceil_lt_add_one (by linarith only [h₁] : 0 ≤ 9*z),h₁]
  · have hu : 9*z ≤ (D:ℝ)+1 := by
      unfold D
      push_cast
      linarith only [Nat.le_ceil (9*z)]
    have hsq := pow_le_pow_left₀ (by linarith only [h₁] : 0 ≤ 9*z) hu 2
    have hdiv : 80*((j:ℝ)/δ) ≤ ((D:ℝ)+1)^2 := by
      rw [← hz]
      nlinarith only [hsq,sq_nonneg z]
    rw [← mul_div_assoc,div_le_iff₀ hd,mul_comm _ δ] at hdiv
    exact hdiv

end QuantumCommon
