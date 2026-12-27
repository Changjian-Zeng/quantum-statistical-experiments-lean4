import CentralTargetRates

namespace NonorthogonalBalancing
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem bal_gram_le (X : Sq A) (s : ℝ) (h : ‖X‖ ≤ s) :
    Xᴴ * X ≤ ((s*s:ℝ):ℂ) • (1 : Sq A) := by
  have hs := (norm_nonneg _).trans h
  have hq := (CStarAlgebra.norm_le_iff_le_algebraMap (Xᴴ * X)
    (mul_nonneg hs hs) (posSemidef_conjTranspose_mul_self X).nonneg).mp
    (by rw [l2_opNorm_conjTranspose_mul_self]; exact mul_self_le_mul_self (norm_nonneg _) h)
  simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using hq

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem bal_kron_mono {U V : Sq A} {W : Sq B} (h : U ≤ V) (hw : W.PosSemidef) :
    U ⊗ₖ W ≤ V ⊗ₖ W := by
  apply Matrix.le_iff.mpr
  have e : V ⊗ₖ W - U ⊗ₖ W = (V-U) ⊗ₖ W := by
    ext x y
    simp only [Matrix.sub_apply,kroneckerMap_apply,sub_mul]
  rw [e]
  exact (Matrix.le_iff.mp h).kronecker hw

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem bal_kron_mono_right {U : Sq A} {V W : Sq B} (hu : U.PosSemidef) (h : V ≤ W) :
    U ⊗ₖ V ≤ U ⊗ₖ W := by
  apply Matrix.le_iff.mpr
  have e : U ⊗ₖ W - U ⊗ₖ V = U ⊗ₖ (W-V) := by
    ext x y
    simp only [Matrix.sub_apply,kroneckerMap_apply,mul_sub]
  rw [e]
  exact hu.kronecker (Matrix.le_iff.mp h)

theorem bal_kron_norm (X : Sq A) (Y : Sq B) :
    ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have hx := bal_gram_le X _ le_rfl
  have hy := bal_gram_le Y _ le_rfl
  have hw := bal_kron_mono hx (posSemidef_conjTranspose_mul_self Y)
  have hz := hw.trans (bal_kron_mono_right
    ((posSemidef_conjTranspose_mul_self X).nonneg.trans hx).posSemidef hy)
  rw [mul_kronecker_mul,← conjTranspose_kronecker, smul_kronecker,kronecker_smul,
    one_kronecker_one,smul_smul,← Complex.ofReal_mul,mul_mul_mul_comm ‖X‖] at hz
  have ht := (CStarAlgebra.norm_le_iff_le_algebraMap ((X ⊗ₖ Y)ᴴ * (X ⊗ₖ Y))
    (r := (‖X‖ * ‖Y‖)*(‖X‖ * ‖Y‖)) (by positivity)
    (posSemidef_conjTranspose_mul_self _).nonneg).mpr
    (by simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using hz)
  rw [l2_opNorm_conjTranspose_mul_self] at ht
  nlinarith [mul_nonneg (norm_nonneg X) (norm_nonneg Y)]

theorem bal_inverse (M : Sq A) {θ : ℝ} (hθ : 0 ≤ θ) (ht : θ ≤ 1/2)
    (hl : ((1-θ:ℝ):ℂ) • (1:Sq A) ≤ M) (hu : M ≤ 1) :
    M⁻¹ * M = 1 ∧ M * M⁻¹ = 1 ∧ ‖M⁻¹‖ ≤ 2 ∧ ‖1-M‖ ≤ θ := by
  have hp : M.PosDef := by
    have h : (0:ℂ) < ((1-θ:ℝ):ℂ) := Complex.real_lt_real.mpr (by linarith)
    simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul h).add_posSemidef (Matrix.le_iff.mp hl)
  have hi := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hx := Matrix.nonsing_inv_mul M hi
  have hy := Matrix.mul_nonsing_inv M hi
  have hg : ‖1-M‖ ≤ θ := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hθ (sub_nonneg.mpr hu)).mpr
    rw [Algebra.algebraMap_eq_smul_one, sub_le_comm]
    simpa only [Complex.coe_smul, sub_smul, one_smul] using hl
  refine ⟨hx,hy,?_,hg⟩
  have hM := (norm_add_le (1:Sq A) ((1-M)*M⁻¹)).trans (add_le_add
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ zero_le_one).mpr le_rfl)
    ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (hg.trans ht) (norm_nonneg _))))
  rw [Matrix.sub_mul,Matrix.one_mul,hy,add_sub_cancel] at hM
  linarith

end NonorthogonalBalancing
