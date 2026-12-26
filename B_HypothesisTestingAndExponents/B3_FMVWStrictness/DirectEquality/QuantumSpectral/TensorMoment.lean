import QuantumSpectral.TensorMomentBasic

/-! The tilted matrix, positive trace powers and eigenbasis readout. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {B M : Space d} {p : ℝ}

theorem tilt_psd (pb : B.PosSemidef) (pm : M.PosSemidef) (h : ℝ) :
    (tilt B M h).PosSemidef := by
  have u := pm.mul_mul_conjTranspose_same (matPosRpow B (-h/2))
  rw [(isPSD_matPosRpow pb.isHermitian _).1.eq] at u
  exact u

theorem tilt_tensor (pb : B.PosSemidef) (_pm : M.PosSemidef) (h : ℝ) (n : ℕ) :
    tilt (matTensorPow B n) (matTensorPow M n) h = matTensorPow (tilt B M h) n := by
  unfold tilt
  rw [moment_power_tensor pb,word_mul,word_mul]

theorem moment_tensor (pm : M.PosSemidef) (p : ℝ) (n : ℕ) :
    (matPosRpow (matTensorPow M n) p).trace.re = (matPosRpow M p).trace.re ^ n := by
  have e : (matPosRpow M p).trace = ((matPosRpow M p).trace.re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact isHermitian_trace_im_zero (isPSD_matPosRpow pm.isHermitian p).1
  rw [moment_power_tensor pm,matTensorPow_trace]
  conv_lhs => rw [e,← Complex.ofReal_pow,Complex.ofReal_re]

theorem moment_basis (pm : M.PosSemidef) (hp : 0 < p) :
    ∃ U : Space d, U * Uᴴ = 1 ∧
      (∑ i, ((Uᴴ * M * U) i i).re ^ p) = (matPosRpow M p).trace.re := by
  let h := pm.isHermitian
  let U : Space d := h.eigenvectorUnitary
  let ev := h.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul h.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose h.eigenvectorUnitary
  have hd : M = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq h
  have hd' : Uᴴ * M * U = diagonal (fun i => (ev i : ℂ)) := by
    rw [hd,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,
      hu,Matrix.mul_one]
  refine ⟨U,hv,?_⟩
  rw [hd',matPosRpow_eq_of_unitary_diag h hu hv ev hd p,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.trace_diagonal,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diagonal_apply_eq,Complex.ofReal_re]
  rcases ((moment_isPSD pm).eigenvalues_nonneg i).eq_or_lt with e | e
  · have z : ev i = 0 := e.symm
    rw [z,Real.zero_rpow hp.ne',ite_eq_right (lt_irrefl _)]
  · rw [ite_eq_left (show 0 < ev i from e)]

end QuantumSpectral

#print axioms QuantumSpectral.tilt_psd
#print axioms QuantumSpectral.tilt_tensor
#print axioms QuantumSpectral.moment_tensor
#print axioms QuantumSpectral.moment_basis
