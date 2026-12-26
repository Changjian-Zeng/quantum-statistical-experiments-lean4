import Views

/-! Exact rational certificates for the trace of the target geometric
mean and comparison with a power of the common source trace. -/
namespace QuantumCommon
open QCert Matrix

theorem sharp_right_trace : rightC.trace.re ≤ (1241:ℝ)/10000 := by
  have hl : (20000:ℝ)/1241 ≤ Real.sqrt rightT := by
    rw [Real.le_sqrt (by norm_num) (by linarith [rightT_lt]), view_t]
    norm_num
  rw [rightC,trace_smul,trace_add,rightR_valid.2,rightS_valid.2,smul_eq_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    Complex.ofReal_re, inv_mul_eq_div, div_le_iff₀ (by linarith : 0 < Real.sqrt rightT)]
  linarith

theorem sharp_power : (1241:ℝ)/10000 < ((255:ℝ)/256*(361/362))^312 := by
  rw [show (312:ℕ) = 78*4 by decide, pow_mul]
  norm_num

end QuantumCommon
