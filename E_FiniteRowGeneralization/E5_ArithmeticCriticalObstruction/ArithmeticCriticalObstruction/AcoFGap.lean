import AcoFTrace

namespace ArithmeticCriticalObstruction
open Matrix Finset QuantumCommon BlockDiagMemory QCert
open scoped MatrixOrder ComplexOrder Kronecker

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype G] [DecidableEq G]

omit [DecidableEq I] in
theorem f_gap_term (K : Matrix J I ℂ) (D : Sq I) (T V : Sq J) (B : Sq I)
    (hD : Dᴴ = D) (hT : Tᴴ = T) (hv : V*T=1) (hw : T*V=1) :
    (V * ((T*K-K*D)*B*(T*K-K*D)ᴴ)).trace =
      (T * (K*B*Kᴴ)).trace - (K*(B*D)*Kᴴ).trace -
      (K*(D*B)*Kᴴ).trace + (V * (K*(D*B*D)*Kᴴ)).trace := by
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hD,hT]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub]
  simp only [← Matrix.mul_assoc,hv,Matrix.one_mul]
  rw [Matrix.trace_mul_comm _ T,Matrix.trace_mul_comm _ T]
  simp only [← Matrix.mul_assoc,hw,Matrix.one_mul]
  abel

theorem f_gap (Φ : CPTPMap I J) (B : Sq I) (C : Sq J) (m : I → ℝ) (r : J → ℝ)
    (hr : ∀ j, 0 < r j) (hb : Φ.apply B = C)
    (ha : Φ.apply (FDiag m * B * FDiag m) = FDiag r * C * FDiag r) :
    (∑ k, (FDiag (fun i => (r i)⁻¹) *
      ((FDiag r*Φ.kraus k-Φ.kraus k*FDiag m)*B*
        (FDiag r*Φ.kraus k-Φ.kraus k*FDiag m)ᴴ)).trace) =
      (FDiag r*C).trace - (FDiag m*B).trace - (FDiag m*B).trace + (FDiag r*C).trace := by
  obtain ⟨hw,hv⟩ := f_diag_cancel r hr
  simp_rw [fun k => f_gap_term (Φ.kraus k) _ _ _ B (f_diag_conj m) (f_diag_conj r) hv hw]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
  simp only [← Matrix.trace_sum,← Matrix.mul_sum]
  change (FDiag r*Φ.apply B).trace - (Φ.apply (B*FDiag m)).trace -
    (Φ.apply (FDiag m*B)).trace +
    (FDiag (fun i => (r i)⁻¹) * Φ.apply (FDiag m*B*FDiag m)).trace = _
  rw [hb,ha,Φ.apply_trace,Φ.apply_trace,Matrix.trace_mul_comm B,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.trace_mul_comm C]

end ArithmeticCriticalObstruction
