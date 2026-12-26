import QuantumSpectral.TensorMomentLog
import QuantumSpectral.SplitTestEndpoint

/-! Comparison at arbitrary finite dimension and positive real order. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {A : Space d} {p c : ℝ}

theorem moment_trace_bound (pa : A.PosSemidef) (le : A ≤ c • (1 : Space d))
    (hp : 0 < p) : (matPosRpow A p).trace.re ≤ (d:ℝ) * c ^ p := by
  obtain ⟨U,hu,eq⟩ := moment_basis pa hp
  have h : Uᴴ * U = 1 := mul_eq_one_comm.mp hu
  have k := (Matrix.le_iff.mp le).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,h] at k
  rw [← eq]
  calc
    _ ≤ ∑ _i : Fin d, c ^ p := by
      apply Finset.sum_le_sum
      intro i _
      have low := (Complex.nonneg_iff.mp
        (show 0 ≤ (Uᴴ * A * U) i i from (pa.conjTranspose_mul_mul_same U).diag_nonneg)).1
      have up : 0 ≤ (c • (1 : Space d) - Uᴴ * A * U) i i := k.diag_nonneg
      rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,
        sub_nonneg] at up
      exact Real.rpow_le_rpow low (Complex.le_def.mp up).1 hp.le
    _ = _ := by simp [nsmul_eq_mul]

theorem moment_norm_bound (pa : A.PosSemidef) (hp : 0 < p) :
    schattenNorm A p ≤ (d:ℝ) ^ (1/p) * opNorm A := by
  have op := opNorm_nonneg A
  have le := (split_op_le pa op).mp le_rfl
  have nn := (isPSD_matPosRpow pa.isHermitian p).trace_re_nonneg
  rw [moment_psd_norm pa hp]
  apply (Real.rpow_le_rpow nn (moment_trace_bound pa le hp) (one_div_pos.mpr hp).le).trans_eq
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg op p),
    ← Real.rpow_mul op,mul_one_div_cancel hp.ne',Real.rpow_one]

end QuantumSpectral

#print axioms QuantumSpectral.moment_trace_bound
#print axioms QuantumSpectral.moment_norm_bound
