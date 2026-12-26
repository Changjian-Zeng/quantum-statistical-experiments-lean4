import QuantumSpectral.TensorMomentFactor

/-! The closed operator ball at the right endpoint. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {B X Y : Space d}

theorem moment_contract_iff (pb : B.PosSemidef) (X : Space d) :
    X * Xᴴ ≤ B ↔ ∃ Y : Space d, X = matPosRpow B (1/2) * Y ∧ Y * Yᴴ ≤ 1 := by
  have r := gram_factor X (matPosRpow B (1/2))
  rw [(isPSD_matPosRpow pb.isHermitian _).1.eq,
    matPosRpow_mul_matPosRpow pb.isHermitian,add_halves,
    matPosRpow_one_eq_self (moment_isPSD pb)] at r
  simpa only [and_comm] using r

theorem moment_op_le (Y : Space d) : opNorm Y ≤ 1 ↔ Y * Yᴴ ≤ 1 := by
  by_cases hd : 0 < d
  · let pm := isPSD_mul_conjTranspose Y
    let U : Space d := pm.1.eigenvectorUnitary
    let ev := pm.1.eigenvalues
    have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pm.1.eigenvectorUnitary
    have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pm.1.eigenvectorUnitary
    have hdiag : Y * Yᴴ = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := isHermitian_spectral_eq pm.1
    rw [← sq_le_one_iff₀ (opNorm_nonneg Y),
      opNorm_sq_eq_of_unitary_diag hd Y hu hv ev pm.eigenvalues_nonneg hdiag,
      Matrix.le_iff]
    let R := diagonal (fun i => (1:ℂ) - (ev i : ℂ))
    have eq : 1 - Y * Yᴴ = U * R * Uᴴ := by
      have k : R = 1 - diagonal (fun i => (ev i : ℂ)) := by
        ext i j
        by_cases e : i = j
        · subst j; simp [R]
        · simp [R,e]
      rw [k,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv,← hdiag]
    rw [eq]
    constructor
    · intro h
      apply PosSemidef.mul_mul_conjTranspose_same
      apply PosSemidef.diagonal
      intro i
      apply sub_nonneg.mpr
      rw [Complex.le_def]
      exact ⟨(Finset.le_sup' ev (Finset.mem_univ i)).trans h,rfl⟩
    · intro h
      refine Finset.sup'_le _ _ ?_
      intro i _
      have a := h.conjTranspose_mul_mul_same U
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one] at a
      have k : 0 ≤ R i i := a.diag_nonneg
      rw [show R i i = 1 - (ev i : ℂ) from diagonal_apply_eq _ _,sub_nonneg] at k
      exact (Complex.le_def.mp k).1
  · have dz : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    simp only [opNorm,hd,↓reduceDIte]
    exact iff_of_true zero_le_one (le_of_eq (Subsingleton.elim _ _))

theorem moment_op_iff (pb : B.PosSemidef) (X : Space d) :
    X * Xᴴ ≤ B ↔ ∃ Y : Space d, X = matPosRpow B (1/2) * Y ∧ opNorm Y ≤ 1 := by
  simp only [moment_op_le,moment_contract_iff pb X]

end QuantumSpectral

#print axioms QuantumSpectral.moment_contract_iff
#print axioms QuantumSpectral.moment_op_le
#print axioms QuantumSpectral.moment_op_iff
