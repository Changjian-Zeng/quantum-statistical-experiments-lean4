import FormBase

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 2200000

variable {L D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    {A : Sq D} {B : Sq O} {X : L → Sq D} {Y : L → Sq O}

theorem form_sqrt_sum (ha : A.PosDef) (hb : B.PosDef) :
    CFC.sqrt (blk A B) = blk (CFC.sqrt A) (CFC.sqrt B) := by
  have hp : (blk (CFC.sqrt A) (CFC.sqrt B)).PosDef := positive_sum (form_sqrt_pos ha) (form_sqrt_pos hb)
  have e : blk (CFC.sqrt A) (CFC.sqrt B) ^ 2 = blk A B := by
    rw [sq,blk_mul,CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg]
  rw [← e,CFC.sqrt_sq _ hp.posSemidef.nonneg]

theorem form_sqrt_prod (ha : A.PosDef) (hb : B.PosDef) :
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  have hp := positive_kron (form_sqrt_pos ha) (form_sqrt_pos hb)
  have e : (CFC.sqrt A ⊗ₖ CFC.sqrt B) ^ 2 = A ⊗ₖ B := by
    rw [sq,← mul_kronecker_mul,CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self _ hb.posSemidef.nonneg]
  rw [← e,CFC.sqrt_sq _ hp.posSemidef.nonneg]

theorem form_inv_sum (ha : A.PosDef) (hb : B.PosDef) :
    (blk A B)⁻¹ = blk A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [blk_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit)]
  exact fromBlocks_one

theorem form_inv_prod (ha : A.PosDef) (hb : B.PosDef) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← mul_kronecker_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit),one_kronecker_one]

theorem form_sum (b : L) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) :
    formAt b (fun i => blk (X i) (Y i)) = fun i => blk (formAt b X i) (formAt b Y i) := by
  funext i
  by_cases hi : i = b
  · rw [hi,form_at_base,form_at_base,form_at_base,form_sqrt_sum (hx b) (hy b)]
  rw [form_at_other _ _ hi,form_at_other _ _ hi,form_at_other _ _ hi,
    form_sqrt_sum (hx b) (hy b),form_inv_sum (hx i) (hy i),blk_mul,blk_mul,
    form_sqrt_sum (form_sandwich_pos (hx b) (hx i)) (form_sandwich_pos (hy b) (hy i))]

theorem form_prod (b : L) (hx : ∀ i, (X i).PosDef) (hy : ∀ i, (Y i).PosDef) :
    formAt b (fun i => X i ⊗ₖ Y i) = fun i => formAt b X i ⊗ₖ formAt b Y i := by
  funext i
  by_cases hi : i = b
  · rw [hi,form_at_base,form_at_base,form_at_base,form_sqrt_prod (hx b) (hy b)]
  rw [form_at_other _ _ hi,form_at_other _ _ hi,form_at_other _ _ hi,
    form_sqrt_prod (hx b) (hy b),form_inv_prod (hx i) (hy i),
    ← mul_kronecker_mul,← mul_kronecker_mul,
    form_sqrt_prod (form_sandwich_pos (hx b) (hx i)) (form_sandwich_pos (hy b) (hy i))]

theorem factors_sum (b : L) (X Y : Packet L) :
    factors b (X.sum Y) = (factors b X).sum (factors b Y) := by
  unfold factors Packet.sum
  congr 1
  exact form_sum b X.hp Y.hp

theorem factors_prod (b : L) (X Y : Packet L) :
    factors b (X.prod Y) = (factors b X).prod (factors b Y) := by
  unfold factors Packet.prod
  congr 1
  exact form_prod b X.hp Y.hp

theorem factors_one (b : L) : factors b (Packet.one L) = Packet.one L := by
  unfold factors Packet.one
  congr 1
  funext i
  by_cases hi : i = b
  · rw [hi,form_at_base]
    exact CFC.sqrt_one
  rw [form_at_other _ _ hi]
  simp

end CongruentForms
#print axioms CongruentForms.form_sqrt_sum
#print axioms CongruentForms.form_sqrt_prod
#print axioms CongruentForms.form_inv_sum
#print axioms CongruentForms.form_inv_prod
#print axioms CongruentForms.form_sum
#print axioms CongruentForms.form_prod
#print axioms CongruentForms.factors_sum
#print axioms CongruentForms.factors_prod
#print axioms CongruentForms.factors_one