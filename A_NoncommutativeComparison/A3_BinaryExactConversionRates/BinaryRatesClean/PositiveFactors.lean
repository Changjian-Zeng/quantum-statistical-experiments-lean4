import ChartFactors

noncomputable section
namespace JointGrid
open RegularBridge WindowBridge Matrix QuantumCommon QCert Real BlockDiagMemory
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {I J : Type} {X : Sq I} {Y : Sq J} {s c : ℝ}

theorem positive_kron (hp : X.PosDef) (hq : Y.PosDef) :
    (X ⊗ₖ Y).PosDef := hp.kronecker hq

theorem positive_scale (hp : X.PosDef) (hc : 0 < c) : (c • X).PosDef := hp.smul hc

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem factor_label (hp : X.PosDef) (ne : s ≠ 0) :
    ∃ M : Sq I, M.PosDef ∧ massPower M (-s/2) = X := by
  have h : (X^2).PosDef := (hp.posSemidef.pow 2).posDef_iff_isUnit.mpr (hp.isUnit.pow 2)
  simpa only [CFC.sqrt_sq _ hp.posSemidef.nonneg] using label_definite h ne

theorem positive_sum (hp : X.PosDef) (hq : Y.PosDef) :
    (Matrix.fromBlocks X 0 0 Y).PosDef := by
  let inv := hp.isUnit.invertible
  have ps : (Matrix.fromBlocks X 0 0 Y).PosSemidef := by
    simpa using (hp.fromBlocks₁₁ (0 : Matrix I J ℂ) Y).mpr (by simpa using hq.posSemidef)
  rw [ps.posDef_iff_isUnit,Matrix.isUnit_iff_isUnit_det,Matrix.det_fromBlocks_zero₂₁]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit).mul ((Matrix.isUnit_iff_isUnit_det _).mp hq.isUnit)

end JointGrid
#print axioms JointGrid.factor_label
#print axioms JointGrid.positive_kron
#print axioms JointGrid.positive_sum
#print axioms JointGrid.positive_scale
