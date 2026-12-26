import QuantumCommon.CommonCompare

/-! Simultaneous congruence coordinates tensor across unrelated index
types. No nonzero diagonal or invertible state hypothesis is needed. -/
noncomputable section
namespace QuantumCommon
open QCert Matrix
open scoped ComplexOrder Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {V : Sq I} {W : Sq J}

def diagForm (V : Sq I) (a : I → ℝ) : Sq I :=
  V * diagonal (fun i => (a i : ℂ)) * Vᴴ

theorem unit_tensor (hv : IsUnit V) (hw : IsUnit W) : IsUnit (V ⊗ₖ W) := by
  have hv' := V.isUnit_iff_isUnit_det.mp hv
  have hw' := W.isUnit_iff_isUnit_det.mp hw
  refine ⟨⟨V ⊗ₖ W, V⁻¹ ⊗ₖ W⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← mul_kronecker_mul, Matrix.mul_nonsing_inv _ hv',
      Matrix.mul_nonsing_inv _ hw', one_kronecker_one]
  · rw [← mul_kronecker_mul, Matrix.nonsing_inv_mul _ hv',
      Matrix.nonsing_inv_mul _ hw', one_kronecker_one]

omit [DecidableEq I] [DecidableEq J] in
theorem colMass_tensor (V : Sq I) (W : Sq J) (i : I) (j : J) :
    colMass (V ⊗ₖ W) (i,j) = colMass V i * colMass W j := by
  have him : ((Vᴴ*V) i i).im = 0 :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self V).diag_nonneg).2.symm
  unfold colMass
  rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  change ((Vᴴ*V) i i * (Wᴴ*W) j j).re = _
  rw [Complex.mul_re, him, zero_mul, sub_zero]

theorem diagForm_tensor (V : Sq I) (W : Sq J) (a : I → ℝ) (b : J → ℝ) :
    diagForm V a ⊗ₖ diagForm W b = diagForm (V ⊗ₖ W) (fun ij => a ij.1 * b ij.2) := by
  simp only [diagForm, mul_kronecker_mul, diagonal_kronecker_diagonal,
    conjTranspose_kronecker, Complex.ofReal_mul]

end QuantumCommon
