import QuantumSpectral.MeetCap

noncomputable section
namespace QuantumSpectral
open Set Filter Topology Matrix ZeroInterDuality
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

variable {d m n : ℕ}


def shortR0 : ℝ := -Real.log (2*Real.sqrt ((10/33)*(8/33)))

def shortSlope (r h : ℝ) := r-shortR0 - Real.log 2 / 2 * Real.tanh (h * Real.log 2)

theorem shortU_log (h : ℝ) :
    Real.log (shortU h) = -h*Real.log (10/33) + Real.log (Real.cosh (h * Real.log 2)) := by
  have e : shortU h = Real.exp (-h*Real.log (10/33)) * Real.cosh (h * Real.log 2) := by
    rw [shortU,Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos (by norm_num),
      Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add]
    have a : Real.log (20/33) = Real.log (10/33)+Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have b : Real.log (5/33) = Real.log (10/33)-Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [a,b,add_comm (Real.exp (-h * Real.log (10/33) + h * Real.log 2))]
    congr 3 <;> ring
  rw [e,Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne',Real.log_exp]

theorem short_cap_log (r h : ℝ) :
    Real.log (shortCap r h) = h*(r-shortR0) - Real.log 2 - Real.log (Real.cosh (h * Real.log 2))/2 := by
  have u := shortU_pos h
  have v := shortV_pos h
  have x : 0 < shortX h := by unfold shortX; positivity
  have sr : shortR = -(Real.log 2 + Real.log (8/33)) := by
    rw [shortR,← Real.log_mul (by norm_num) (by norm_num),← Real.log_inv]
    norm_num
  rw [shortCap,Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_sqrt (by positivity),
    Real.log_mul x.ne' (by norm_num),one_div,Real.log_inv,shortX,Real.log_div v.ne' (by positivity),
    Real.log_mul (by norm_num) u.ne',shortU_log,shortV,Real.log_rpow (by norm_num),
    shortR0,Real.log_mul (by norm_num) (by positivity),Real.log_sqrt (by norm_num),
    Real.log_mul (by norm_num) (by norm_num),sr]
  ring

theorem short_slope_deriv (r h : ℝ) :
    HasDerivAt (fun x => Real.log (shortCap r x)) (shortSlope r h) h := by
  have d : HasDerivAt (fun x => x * Real.log 2) (Real.log 2) h := by
    simpa using (hasDerivAt_id' h).mul_const (Real.log 2)
  have c : HasDerivAt (fun x => Real.cosh (x * Real.log 2))
      (Real.sinh (h * Real.log 2) * Real.log 2) h := by
    simp only [Real.cosh_eq,Real.sinh_eq]
    convert (d.exp.add d.neg.exp).div_const 2 using 1
    simp only [Pi.neg_apply]
    ring
  have v : HasDerivAt (fun x => x * (r-shortR0)) (r-shortR0) h := by
    simpa using (hasDerivAt_id' h).mul_const (r-shortR0)
  simp only [short_cap_log]
  convert (v.sub_const (Real.log 2)).sub ((c.log (Real.cosh_pos _).ne').div_const 2) using 1
  rw [shortSlope,Real.tanh_eq_sinh_div_cosh]
  ring

theorem short_slope_zero (r : ℝ) : shortSlope r 0 = r-shortR0 := by
  simp [shortSlope,Real.tanh_eq_sinh_div_cosh]

theorem short_slope_one (r : ℝ) : shortSlope r 1 = r-shortR0 - 3/10*Real.log 2 := by
  rw [shortSlope,one_mul,Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,
    Real.exp_neg,Real.exp_log (by norm_num)]
  ring


theorem short_slope_strict (r : ℝ) : StrictAnti (shortSlope r) := by
  intro a b lt
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (half_pos lp)
  rw [Real.tanh_eq_sinh_div_cosh,Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
  simp only [Real.cosh_eq,Real.sinh_eq]
  have k := mul_lt_mul_of_pos_right lt lp
  have h := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg k))
    (Real.exp_pos (a * Real.log 2))
  have l := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr k)
    (Real.exp_pos (-(a * Real.log 2)))
  linarith only [h,l]

end QuantumSpectral

#print axioms QuantumSpectral.shortR0
#print axioms QuantumSpectral.shortSlope
#print axioms QuantumSpectral.shortU_log
#print axioms QuantumSpectral.short_cap_log
#print axioms QuantumSpectral.short_slope_deriv
#print axioms QuantumSpectral.short_slope_zero
#print axioms QuantumSpectral.short_slope_one
#print axioms QuantumSpectral.short_slope_strict
