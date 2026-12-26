import QuantumCommon.ArcRootWordDiagonal

/-! Basis-independent separation by a shifted relative word whenever
the commutator has a nonzero cubic trace in dimension three. -/
namespace QuantumCommon
open Matrix QCert
open scoped ComplexOrder
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {R B D C W : Sq I}

theorem arcRootWord_basis (hr : R.PosDef) (hd : D.PosDef)
    (hw : Wᴴ * W = 1) (hw' : W * Wᴴ = 1) (er : R = W * D * Wᴴ) (eb : B = W * C * Wᴴ) :
    arcRootWordModular R B = arcRootWordModular D C := by
  have hi : R⁻¹ = W * D⁻¹ * Wᴴ := by
    apply hr.isUnit.mul_left_cancel
    rw [Matrix.mul_nonsing_inv _ (R.isUnit_iff_isUnit_det.mp hr.isUnit),er]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul,← Matrix.mul_assoc D D⁻¹,Matrix.mul_nonsing_inv _ (D.isUnit_iff_isUnit_det.mp hd.isUnit),
      Matrix.one_mul,hw']
  have mul (A E : Sq I) : W * A * Wᴴ * (W * E * Wᴴ) = W * (A * E) * Wᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_assoc _ Wᴴ W,hw,Matrix.mul_one,
      Matrix.mul_assoc _ A E]
  rw [arcRootWord_modular hr,arcRootWord_modular hd,hi,er,eb]
  simp only [mul]
  rw [trace_mul_cycle,hw,Matrix.one_mul]

theorem arcRootWord_cube {A P : Sq (Fin 3)} (ha : A.PosDef)
    (hc : ((A * P - P * A)^3).trace ≠ 0) :
    arcRootWordModular A P ≠ arcRootWordModular Aᵀ Pᵀ := by
  let U := (ha.1.eigenvectorUnitary : Sq (Fin 3))
  let D := realDiag ha.1.eigenvalues
  let C := Uᴴ * P * U
  have hd : D.PosDef := realDiag_pos ha.eigenvalues_pos
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self ha.1.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self ha.1.eigenvectorUnitary
  have ea : A = U * D * Uᴴ := spec_eq ha.1
  have ep : P = U * C * Uᴴ := by
    unfold C
    simp only [Matrix.mul_assoc,hv,Matrix.mul_one]
    rw [← Matrix.mul_assoc,hv,Matrix.one_mul]
  have e : A * P - P * A = U * (D*C-C*D) * Uᴴ := by
    rw [ea,ep,Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,hu, Matrix.one_mul,← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]
  have hc' : ((D*C-C*D)^3).trace ≠ 0 := by
    have hpow (E : Sq (Fin 3)) (n : ℕ) : (U * E * Uᴴ)^n = U * E^n * Uᴴ := by
      induction n with
      | zero => rw [pow_zero,pow_zero,Matrix.mul_one,hv]
      | succ n ih =>
        rw [pow_succ,ih,pow_succ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U,hu,Matrix.one_mul]
    rwa [e,hpow,trace_mul_cycle,hu,Matrix.one_mul] at hc
  have h₁ : Uᴴᵀᴴ * Uᴴᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,
      conjTranspose_conjTranspose,← transpose_mul,hu,transpose_one]
  have h₂ : Uᴴᵀ * Uᴴᵀᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose,
      conjTranspose_conjTranspose,← transpose_mul,hv,transpose_one]
  have e₁ : Aᵀ = Uᴴᵀ * D * Uᴴᵀᴴ := by rw [ea]; exact diag_transpose _ _
  have e₂ : Pᵀ = Uᴴᵀ * Cᵀ * Uᴴᵀᴴ := by
    rw [ep,transpose_mul,transpose_mul,conjTranspose_transpose_eq_transpose_conjTranspose,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [arcRootWord_basis ha hd hu hv ea ep,arcRootWord_basis ha.transpose hd h₁ h₂ e₁ e₂]
  exact arcRootWord_diagonal hd C hc'

end QuantumCommon
