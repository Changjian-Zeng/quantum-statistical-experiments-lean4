import QuantumCommon.SourceTilt
import QuantumCommon.PhaseGaussian

/-! Uniform binomial estimates from a positive-radius contour through the mean. -/
namespace QuantumCommon
open Real Polynomial

variable {p q r a b e ℓ : ℝ} {m j : ℕ}

private theorem source_binomial_coeff (m j : ℕ) :
    |spinCoeff 1 1 m 0 j| = m.choose j := by
  have h : C (1:ℝ) + C (1:ℝ)*X = X + C 1 := by simp [add_comm]
  simp only [spinCoeff, spinPoly, Nat.sub_zero, pow_zero, mul_one, h, coeff_X_add_C_pow,
    one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

theorem source_binomial (hm : 0 < m) (hj : j ≤ m) (hr : 0 < r) (hr' : r < 1/2) :
    (m.choose j:ℝ) * (1-r)^(m-j) * r^j ≤ √(π/8)/√(r*(1-r)*m) := by
  have ht : 0 < 1-r := by linarith
  let z := r/(1-r)
  have hz : 0 < z := div_pos hr ht
  have h₁ : 0 < 1+1*z := by positivity
  have h₂ : 0 < 1-1*z := by
    rw [one_mul, sub_pos]
    exact (div_lt_one ht).mpr (by linarith)
  have hi : 1+1*z = 1/(1-r) := by unfold z; field_simp; ring
  have hv : phaseCurvature 1 1 z m 0 = r*(1-r)*m := by
    rw [phaseCurvature, hi, Nat.sub_zero, Nat.cast_zero, zero_div, sub_zero]
    unfold z
    field_simp
  have hh : phaseHeight 1 1 z m 0 = (1/(1-r))^m := by
    rw [phaseHeight,hi,Nat.sub_zero,pow_zero,mul_one]
  have hf := phase_coeff_bound m 0 j hz h₁ h₂ (by rw [hv]; positivity)
  rw [source_binomial_coeff, hh, hv] at hf
  have he := mul_le_mul_of_nonneg_left hf (pow_pos ht m).le
  rw [← mul_assoc ((1-r)^m) ((1/(1-r))^m), ← mul_pow, mul_div_cancel₀ _ ht.ne', one_pow, one_mul] at he
  refine le_trans (le_of_eq ?_) he
  unfold z
  rw [div_pow,show (1-r)^m = (1-r)^(m-j)*(1-r)^j by rw [← pow_add, Nat.sub_add_cancel hj]]
  field_simp

theorem source_binomial_floor (hm : 0 < m) (hj : 2*j ≤ m) (hr : 0 < r) (hr' : r < 1/2) :
    -log (√(π/8)/√(r*(1-r))) ≤ spinEnergy r m j := by
  have ht : 0 < 1-r := by linarith
  have hw : spinWeight r m j 0 ≤ (m.choose j:ℝ)*(1-r)^(m-j)*r^j := by
    rw [spinWeight, Nat.add_zero, Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_self _ (by split <;> positivity)) (pow_pos ht _).le) (pow_pos hr _).le
  have he := hw.trans (source_binomial hm (by omega) hr hr')
  rw [Real.sqrt_mul (by positivity : 0 ≤ r*(1-r)), ← div_div,
    spin_weight_energy hr hr' hm hj (Nat.zero_le _), Nat.cast_zero, mul_zero, add_zero] at he
  have hl := Real.log_le_log (Real.exp_pos _) ((div_le_div_iff_of_pos_right
    (by positivity : 0 < √m)).mp he)
  rw [Real.log_exp] at hl
  linarith only [hl]

theorem source_tilt_uniform (hm : 0 < m) (hj : 2*j ≤ m)
    (hp : 0 < p) (hp' : p < 1/2) (hq : 0 < q) (hq' : q < 1/2)
    (hr : 0 < r) (hr' : r < 1/2) (ha : 0 < a) (hb : 0 < b)
    (hx : a*spinSlope p = ℓ) (hy : b*spinSlope q = 1)
    (hz : (a+b)*spinSlope r = ℓ+1-2*e) :
    (m:ℝ)*sourceLine p q r a b e - (a+b)*log (√(π/8)/√(r*(1-r))) ≤
      a*spinEnergy p m j + b*spinEnergy q m j + e*((m-2*j:ℕ):ℝ) := by
  rw [source_tilt_identity hj hp hp' hq hq' hr hr' hx hy hz, sub_eq_add_neg, ← mul_neg]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (source_binomial_floor hm hj hr hr')
    (add_pos ha hb).le)

end QuantumCommon
