import QuantumCommon.SpinDiagonalize
import QuantumCommon.EnergyShift

noncomputable section
namespace QuantumCommon
open Matrix Real

/-- The spectral logarithm with zero on the null space. -/
def arcLog (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i => ((if i = 0 then Real.log (1-p) else Real.log p : ℝ) : ℂ)

variable {U : Matrix (Fin 2) (Fin 2) ℂ} {z p : ℝ}

private theorem arc_trace_self (hU : Uᴴ * U = 1) (z : ℝ) :
    (trace ((U * spinDiag z 1 * Uᴴ) * (U * arcLog z * Uᴴ))).re =
      (1-z)*log (1-z) + z*log z := by
  rw [Matrix.mul_assoc U (spinDiag z 1), Matrix.mul_assoc,
    Matrix.mul_assoc (spinDiag z 1), ← Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
    ← Matrix.mul_assoc (spinDiag z 1),← Matrix.mul_assoc U,
    trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]
  simp [spinDiag,arcLog,diagonal_mul_diagonal,trace_diagonal,Fin.sum_univ_two]

private theorem arc_trace_row (hU : Uᴴ * U = 1) (i : Fin 2) :
    Complex.normSq (U i 0) + Complex.normSq (U i 1) = 1 := by
  have h := congrArg (fun M => M i i) (mul_eq_one_comm.mp hU)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq,Complex.star_def,Complex.mul_conj,← Complex.ofReal_add] at h
  exact_mod_cast h

private theorem arc_trace_diag (z : ℝ) (i : Fin 2) :
    (U * spinDiag z 1 * Uᴴ) i i =
      ((Complex.normSq (U i 0) * (1-z) + Complex.normSq (U i 1) * z : ℝ) : ℂ) := by
  rw [Matrix.mul_apply,Fin.sum_univ_two,spinDiag,mul_diagonal,mul_diagonal,
    Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,
    mul_right_comm (U i 0),mul_right_comm (U i 1)]
  simp [Complex.mul_conj]

private theorem arc_trace_cross (hU : Uᴴ * U = 1) (z p : ℝ) :
    (trace ((U * spinDiag z 1 * Uᴴ) * arcLog p)).re =
      (1-z)*log (1-p) + z*log p -
        (1-2*z) * (log (1-p)-log p) * Complex.normSq (U 1 0) := by
  have he := congrArg (fun M => M 0 0) hU
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at he
  rw [mul_comm, mul_comm (star (U 1 0)), Complex.star_def,
    Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add] at he
  have hc : Complex.normSq (U 0 0) + Complex.normSq (U 1 0) = 1 := by exact_mod_cast he
  have h₀ := arc_trace_row hU 0
  have h₁ := arc_trace_row hU 1
  rw [trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.diag_apply,arcLog,
    mul_diagonal,mul_diagonal,arc_trace_diag,arc_trace_diag]
  simp only [ite_true,one_ne_zero,ite_false,← Complex.ofReal_mul,← Complex.ofReal_add,
    Complex.ofReal_re]
  rw [show Complex.normSq (U 0 1) = 1-Complex.normSq (U 0 0) by linarith only [h₀],
    show Complex.normSq (U 1 1) = 1-Complex.normSq (U 1 0) by linarith only [h₁],
    show Complex.normSq (U 0 0) = 1-Complex.normSq (U 1 0) by linarith only [hc]]
  ring

theorem arc_trace (hU : Uᴴ * U = 1) (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (hp : 0 < p) (hp' : p < 1/2) :
    (trace ((U * spinDiag z 1 * Uᴴ) * (U * arcLog z * Uᴴ - arcLog p))).re =
      spinDiv z p + (1-2*z) * spinSlope p * Complex.normSq (U 1 0) := by
  have hlog : z * log (z/p) = z * (log z - log p) := by
    rcases hz.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    rw [Real.log_div h.ne' hp.ne']
  have h₁ : 1-p ≠ 0 := by linarith
  rw [mul_sub,trace_sub,Complex.sub_re,arc_trace_self hU,arc_trace_cross hU,
    spinDiv,spinSlope,hlog,Real.log_div (by linarith : 1-z ≠ 0) h₁,Real.log_div h₁ hp.ne']
  ring

end QuantumCommon
