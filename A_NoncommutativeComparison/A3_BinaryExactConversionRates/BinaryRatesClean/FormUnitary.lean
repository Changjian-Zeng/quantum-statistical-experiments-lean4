import FormLaws

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 2300000

variable {L D O : Type} [Fintype D] [DecidableEq D] [Fintype O] [DecidableEq O]
    {A : Sq D} {B : Sq O} {U : Matrix O D ℂ}

theorem form_inv_unitary (ha : A.PosDef) (hb : B.PosDef) (h : U*A = B*U) :
    U * A⁻¹ = B⁻¹ * U := by
  have eq := congrArg (fun T => B⁻¹ * T * A⁻¹) h
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ A,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit),
    Matrix.mul_one,← Matrix.mul_assoc B⁻¹ B,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit),
    Matrix.one_mul] at eq
  exact eq.symm

theorem form_sqrt_unitary (ha : A.PosDef) (_hb : B.PosDef)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1) (h : U*A = B*U) :
    U * CFC.sqrt A = CFC.sqrt B * U := by
  have e : U*A*Uᴴ = B := by rw [h,Matrix.mul_assoc,hv,Matrix.mul_one]
  have sqr := CFC.sqrt_sq _ ((CFC.sqrt_nonneg A).posSemidef.mul_mul_conjTranspose_same U).nonneg
  rw [sq,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,← Matrix.mul_assoc Uᴴ,hu,
    Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc U (CFC.sqrt A),
    CFC.sqrt_mul_sqrt_self A ha.posSemidef.nonneg,e] at sqr
  rw [sqr,Matrix.mul_assoc,hu,Matrix.mul_one]

theorem form_intertwine (b : L) (X Y : Packet L) (U : Matrix Y.D X.D ℂ)
    (hu : Uᴴ * U = 1) (hv : U * Uᴴ = 1)
    (h : ∀ i, U * X.val i = Y.val i * U) :
    ∀ i, U * (show Sq X.D from (factors b X).val i) =
      (show Sq Y.D from (factors b Y).val i) * U := by
  have e := form_sqrt_unitary (X.hp b) (Y.hp b) hu hv (h b)
  intro i
  change U * formAt b X.val i = formAt b Y.val i * U
  by_cases hi : i = b
  · rw [hi,form_at_base,form_at_base,e]
  rw [form_at_other b X.val hi,form_at_other b Y.val hi]
  apply form_sqrt_unitary (form_sandwich_pos (X.hp b) (X.hp i))
    (form_sandwich_pos (Y.hp b) (Y.hp i)) hu hv
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.mul_assoc _ U,
    form_inv_unitary (X.hp i) (Y.hp i) (h i),← Matrix.mul_assoc,Matrix.mul_assoc _ U,
    e,← Matrix.mul_assoc]

end CongruentForms
#print axioms CongruentForms.form_inv_unitary
#print axioms CongruentForms.form_sqrt_unitary
#print axioms CongruentForms.form_intertwine