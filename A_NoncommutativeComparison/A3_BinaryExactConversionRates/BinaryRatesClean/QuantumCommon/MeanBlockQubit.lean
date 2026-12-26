import QuantumCommon.MeanBlockClassic

/-! Exact Uhlmann formula for two qubit states, including zero determinant. -/
namespace QuantumCommon
open QCert Matrix BlockDiagMemory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

theorem mean_qubit_trace_det (S : Sq (Fin 2)) :
    S.trace^2 = (S*S).trace + 2 * S.det := by
  simp [trace,Fin.sum_univ_two,Matrix.mul_apply,det_fin_two]
  ring

theorem mean_qubit_fidelity {A B : Sq (Fin 2)} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    rootFidelity A B ^ 2 = (A*B).trace.re + 2 * Real.sqrt (A.det.re * B.det.re) := by
  let S := CFC.sqrt A
  let R := CFC.sqrt (S * B * S)
  have hs : S*S = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have hr : R*R = S*B*S := CFC.sqrt_mul_sqrt_self _ (mean_fid_sandwich _ hb).nonneg
  have htr : R.trace = (rootFidelity A B : ℂ) := mean_fid_trace A B
  have ht : (R*R).trace = (A*B).trace := by
    rw [hr,trace_mul_cycle,hs]
  have hd : R.det ^ 2 = A.det * B.det := by
    rw [sq,← det_mul,hr,det_mul,det_mul,← hs,det_mul]
    ring
  obtain ⟨hn,hi⟩ := Complex.nonneg_iff.mp (show R.PosSemidef from mean_fid_sqrt_pos _).det_nonneg
  have gi := (Complex.nonneg_iff.mp ha.det_nonneg).2
  have h₁ : R.det.re ^ 2 = A.det.re * B.det.re := by
    have g := congrArg Complex.re hd
    simpa only [sq,Complex.mul_re,← hi,← gi,mul_zero,zero_mul,sub_zero] using g
  have h₂ := congrArg Complex.re (mean_qubit_trace_det R)
  rw [htr,ht,← Complex.ofReal_pow,Complex.ofReal_re,Complex.add_re,Complex.mul_re] at h₂
  rw [← h₁,Real.sqrt_sq hn]
  simpa using h₂

end QuantumCommon