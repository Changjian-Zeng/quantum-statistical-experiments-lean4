import QuantumSpectral.TensorMomentEnds

/-! Matrix factors and Schatten powers, including singular reference matrices. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {B X Y : Space d} {h p : ℝ}

theorem moment_schatten (Y : Space d) (hp : 0 < p) :
    schattenNormPow Y (2*p) = (matPosRpow (Y * Yᴴ) p).trace.re := by
  let pm := isPSD_mul_conjTranspose Y
  let U : Space d := pm.1.eigenvectorUnitary
  let ev := pm.1.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pm.1.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pm.1.eigenvectorUnitary
  have hd : Y * Yᴴ = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq pm.1
  rw [schattenNormPow_eq_of_unitary_diag Y hu hv ev pm.eigenvalues_nonneg hd,
    matPosRpow_eq_of_unitary_diag pm.1 hu hv ev hd p,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.trace_diagonal,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2*p/2 = p by ring,Complex.ofReal_re]
  rcases (pm.eigenvalues_nonneg i).eq_or_lt with e | e
  · have z : ev i = 0 := e.symm
    rw [z,Real.zero_rpow hp.ne',ite_eq_right (lt_irrefl _)]
  · rw [ite_eq_left (show 0 < ev i from e)]

theorem moment_factor (pb : B.PosSemidef) (hp : 0 < p)
    (eq : X = matPosRpow B (h/2) * Y) (le : schattenNormPow Y (2*p) ≤ 1) :
    ∃ D : Space d, D.PosSemidef ∧ (matPosRpow D p).trace.re ≤ 1 ∧
      X * Xᴴ = matPosRpow B (h/2) * D * matPosRpow B (h/2) := by
  rw [moment_schatten Y hp] at le
  refine ⟨Y * Yᴴ,posSemidef_self_mul_conjTranspose Y,le,?_⟩
  rw [eq,Matrix.conjTranspose_mul,(isPSD_matPosRpow pb.isHermitian _).1.eq]
  simp only [Matrix.mul_assoc]

end QuantumSpectral

#print axioms QuantumSpectral.moment_schatten
#print axioms QuantumSpectral.moment_factor
