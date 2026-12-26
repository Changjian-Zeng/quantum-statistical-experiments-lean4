import QuantumCommon.ArcSlackHolderMatrix

/-! The trace power quantity tensorizes on faithful inputs. -/
noncomputable section
namespace QuantumCommon
open Matrix QCert BlockDiagMemory
open scoped ComplexOrder
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] [DecidableEq I] {M : Sq I}

def arcSlackNorm (M : Sq I) (p : ℝ) := (mpow M p).trace.re ^ (1/p)

theorem arcSlack_mpow_psd (hm : M.PosSemidef) (p : ℝ) : (mpow M p).PosSemidef := by
  rw [mpow_eq hm.1]
  exact (mean_block_diag_psd (fun i => Real.rpow_nonneg (hm.eigenvalues_nonneg i) p)
    ).mul_mul_conjTranspose_same _

theorem arcSlackNorm_nonneg (hm : M.PosSemidef) (p : ℝ) : 0 ≤ arcSlackNorm M p :=
  Real.rpow_nonneg (Complex.nonneg_iff.mp (arcSlack_mpow_psd hm p).trace_nonneg).1 _

theorem arcSlackNorm_tensor (hm : M.PosDef) (p : ℝ) (n : ℕ) :
    arcSlackNorm (tensorPowerMat M n) p = (arcSlackNorm M p)^n := by
  have hp := (mpow_posDef hm p).posSemidef
  have ht : 0 ≤ (mpow M p).trace.re := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  have he : (tensorPowerMat (mpow M p) n).trace.re = (mpow M p).trace.re ^ n := by
    have hv : (mpow M p).trace = ((mpow M p).trace.re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
    rw [tensorPowerMat_trace,hv,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]
  rw [arcSlackNorm,arcSlackNorm,index_mpow_tensorPower hm,he,
    ← Real.rpow_natCast_mul ht,← Real.rpow_mul_natCast ht,mul_comm (n:ℝ)]

end QuantumCommon
