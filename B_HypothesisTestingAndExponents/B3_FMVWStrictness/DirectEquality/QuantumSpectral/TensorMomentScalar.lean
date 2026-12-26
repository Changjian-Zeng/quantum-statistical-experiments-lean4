import QuantumSpectral.TensorMomentPositive

/-! A positive trace prevents any ambiguity from the total real logarithm. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {T : Space d} {p : ℝ}

theorem moment_exp_log (pt : T.PosSemidef) (hp : 0 < p)
    (ht : 0 < (matPosRpow T p).trace.re) (a b : ℝ) :
    Real.exp (p*(a-b)) * (matPosRpow T p).trace.re ≤ 1 ↔
      a ≤ b - Real.log (schattenNorm T p) := by
  let v := (matPosRpow T p).trace.re
  have pos := mul_pos (Real.exp_pos (p*(a-b))) ht
  have scale : p * (1/p * Real.log v) = Real.log v := by
    field_simp
  rw [← Real.log_nonpos_iff pos.le,Real.log_mul (Real.exp_pos _).ne' ht.ne',
    Real.log_exp,moment_psd_norm pt hp,Real.log_rpow ht]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hp]
  unfold v at scale
  constructor <;> intro k <;> linarith only [k,scale]

theorem moment_psd_norm_pos (pt : T.PosSemidef) (hp : 0 < p)
    (ht : 0 < (matPosRpow T p).trace.re) : 0 < schattenNorm T p := by
  rw [moment_psd_norm pt hp]
  exact Real.rpow_pos_of_pos ht _

end QuantumSpectral

#print axioms QuantumSpectral.moment_exp_log
#print axioms QuantumSpectral.moment_psd_norm_pos
