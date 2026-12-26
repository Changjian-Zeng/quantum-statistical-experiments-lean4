import QuantumCommon.ArcComparison

noncomputable section
namespace QuantumCommon
open Real

def driftCost (n w k z : ℝ) : ℝ :=
  n * ((k/n-z)^2/w + |k/n-z|^3)

variable {n w k z B : ℝ}

theorem drift_scale (hn : 0 < n) (hw : 0 < w) (hs : w^3 ≤ n) :
    n*(√(n*w)/n)^2/w = 1 ∧ n*(√(n*w)/n)^3 ≤ 1 := by
  have he : n*(√(n*w)/n)^2 = w := by
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨by rw [he,div_self hw.ne'],?_⟩
  rw [pow_succ,← mul_assoc,he,← mul_div_assoc,div_le_iff₀ hn,one_mul]
  apply le_of_sq_le_sq _ hn.le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs hn.le]

theorem drift_cost_bound (hn : 0 < n) (hw : 0 < w) (hs : w^3 ≤ n)
    (hB : 0 ≤ B) (hk : |k-n*z| ≤ B*√(n*w)) :
    driftCost n w k z ≤ B^2+B^3 := by
  have h : |k/n-z| ≤ B*(√(n*w)/n) := by
    rw [show k/n-z=(k-n*z)/n by field_simp, abs_div, abs_of_pos hn,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk hn.le
  obtain ⟨h₂,h₃⟩ := drift_scale hn hw hs
  unfold driftCost
  rw [mul_add]
  apply add_le_add
  · rw [← sq_abs (k/n-z)]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2) hw.le) hn.le).trans ?_
    rw [mul_pow,← mul_div_assoc,mul_left_comm,mul_div_assoc,h₂,mul_one]
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 3) hn.le).trans ?_
    rw [mul_pow,mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) h₃

end QuantumCommon
