import QuantumCommon.StripRatio

noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder

open Real


theorem strip_poly_four {d m : ℝ} (hd : 0 < d) (hm : 0 < m) :
    m^4 ≤ (8/d)^4 * exp (d*m/2) := by
  have ht : m ≤ (8/d)*exp (d*m/8) := by
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < 8/d)]
    rw [show m/(8/d)=d*m/8 by field_simp]
    linarith only [add_one_le_exp (d*m/8)]
  have hx := pow_le_pow_left₀ hm.le ht 4
  rw [mul_pow,← exp_nat_mul,show ((4:ℕ):ℝ)*(d*m/8)=d*m/2 by norm_num;ring] at hx
  exact hx

theorem strip_poly {d m w K : ℝ}
    (hd : 0 < d) (hK : 0 < K) (hw : 1 ≤ w) (hm : w ≤ m) :
    (1+1/(2*(d/w)))*(1+K*√m/(d/w))*√(m/w^3) ≤
      ((1+1/(2*d))*(1+K/d))*m^4 := by
  have hw' : 0 < w := by linarith
  have hm' : 1 ≤ m := hw.trans hm
  have hm₀ : 0 < m := by linarith
  have hs : √m ≤ m := by nlinarith [sq_sqrt (by linarith : 0 ≤ m)]
  have h₁ : 1+1/(2*(d/w)) ≤ (1+1/(2*d))*m := by
    rw [show 1/(2*(d/w))=w/(2*d) by field_simp]
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add hm' (div_le_div_of_nonneg_right hm (by positivity))
  have h₂ : 1+K*√m/(d/w) ≤ (1+K/d)*m^2 := by
    rw [show K*√m/(d/w)=K/d*(√m*w) by field_simp, add_mul,one_mul]
    exact add_le_add (by nlinarith) (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul hs hm hw'.le (by linarith)) (by positivity))
  have h₃ := (sqrt_le_sqrt (div_le_self (show 0 ≤ m by linarith)
    (one_le_pow₀ hw (n:=3)))).trans hs
  apply (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    h₃ (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end QuantumCommon
