import QuantumSpectral.TensorMomentNorm

/-! Positive matrices in the Schatten formula. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {A : Space d} {p : ℝ}

theorem moment_psd_power (pa : A.PosSemidef) (hp : 0 < p) :
    schattenNormPow A p = (matPosRpow A p).trace.re := by
  let h := pa.isHermitian
  let U : Space d := h.eigenvectorUnitary
  let ev := h.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul h.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose h.eigenvectorUnitary
  have hd : A = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq h
  have hs : A * Aᴴ = U * diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [h.eq,hd,conj_unitary_diag_mul hu]
    simp only [Complex.ofReal_mul,pow_two]
  rw [schattenNormPow_eq_of_unitary_diag A hu hv (fun i => ev i ^ 2)
    (fun _ => sq_nonneg _) hs,matPosRpow_eq_of_unitary_diag h hu hv ev hd p,
    Matrix.trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.trace_diagonal,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ne : 0 ≤ ev i := pa.eigenvalues_nonneg i
  rw [Complex.ofReal_re,← Real.rpow_natCast_mul ne,show ((↑(2:ℕ):ℝ)*(p/2)) = p by push_cast; ring]
  rcases ne.eq_or_lt with e|e
  · simp [← e,hp.ne']
  · simp [e]

theorem moment_psd_norm (pa : A.PosSemidef) (hp : 0 < p) :
    schattenNorm A p = (matPosRpow A p).trace.re ^ (1/p) := by
  rw [schattenNorm,moment_psd_power pa hp]

end QuantumSpectral

#print axioms QuantumSpectral.moment_psd_power
#print axioms QuantumSpectral.moment_psd_norm
