import SpcSideForm

namespace SupportCompletion
open Matrix Finset QuantumCommon BlockDiagMemory QCert DirectionalCalibration SymmetricCondition CentralTargetRates CongruentForms
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

theorem side_block_pos (F : Sq I) (hf : 0 ≤ F) {t : ℝ} (ht : 0 ≤ t)
    (hl : t ≤ 1/2) (he : ‖1-F‖ ≤ t) :
    (Matrix.fromBlocks ((2*t) • F) ((1/2:ℝ) • (1-F))
      ((1/2:ℝ) • (1-F)) ((2*t) • F)).PosSemidef := by
  obtain ⟨hp,hn⟩ := side_weights F hf ht hl he
  have h := (hp.posSemidef.conjTranspose_mul_mul_same (Matrix.fromCols (1:Sq I) (1:Sq I))).add
    (hn.posSemidef.conjTranspose_mul_mul_same (Matrix.fromCols (1:Sq I) (-1:Sq I)))
  have hc (A B : Sq I) : (Matrix.fromCols A B)ᴴ = Matrix.fromRows Aᴴ Bᴴ := by
    ext i j
    cases i <;> rfl
  rw [hc,hc,Matrix.fromRows_mul,Matrix.fromRows_mul_fromCols,Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols] at h
  simp only [Matrix.conjTranspose_one,Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.one_mul,Matrix.mul_one,neg_neg,Matrix.fromBlocks_add] at h
  have hdiag : t • F + (1/4:ℝ) • (1-F) + (t • F - (1/4:ℝ) • (1-F)) = (2*t) • F := by
    module
  have hoff : t • F + (1/4:ℝ) • (1-F) + -(t • F - (1/4:ℝ) • (1-F)) =
      (1/2:ℝ) • (1-F) := by module
  rwa [hdiag,hoff] at h

end SupportCompletion
