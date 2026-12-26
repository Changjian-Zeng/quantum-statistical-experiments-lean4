import SymAction

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory JointGrid
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 500000

variable {D E L : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

theorem symAct_posDef {A : Sq D} (h : A.PosDef) (n : ℕ) : (symAct A n).PosDef := by
  rw [symAct_tensor]
  apply (tensorPowerMat_posDef h n).conjTranspose_mul_mul_same
  have inv : Function.LeftInverse (symColumn D n)ᴴ.mulVec (symColumn D n).mulVec := by
    intro x
    rw [Matrix.mulVec_mulVec,sym_iso,Matrix.one_mulVec]
  exact inv.injective

def symPacket (X : Packet L) (n : ℕ) : Packet L where
  D := ↥(typeSet X.D n)
  val := fun i => symAct (X.val i) n
  hp := fun i => symAct_posDef (X.hp i) n

theorem symAct_smul (a : ℝ) (A : Sq D) (n : ℕ) :
    symAct (a • A) n = a^n • symAct A n := by
  have e : tensorPowerMat (a • A) n = a^n • tensorPowerMat A n := by
    ext x y : 1
    simp only [tensorPowerMat_apply,Matrix.smul_apply,Complex.real_smul,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow]
  rw [symAct_tensor,symAct_tensor,e,Matrix.mul_smul,Matrix.smul_mul]

theorem symAct_mono {A B : Sq D} (ha : A.PosSemidef) (le : A ≤ B) (n : ℕ) :
    symAct A n ≤ symAct B n := by
  have p := (indexOrder_tensor_mono ha (Matrix.le_iff.mp le) n).conjTranspose_mul_mul_same
    (symColumn D n)
  rw [Matrix.mul_sub,Matrix.sub_mul] at p
  exact Matrix.le_iff.mpr p

theorem symAct_order {A : Sq D} {B : Sq E} {U : Matrix E D ℂ} {s : ℝ}
    (ha : A.PosDef) (h : U*A*Uᴴ ≤ s • B) (n : ℕ) :
    symAct U n * symAct A n * (symAct U n)ᴴ ≤ s^n • symAct B n := by
  rw [symAct_star,symAct_mul,symAct_mul,← symAct_smul]
  exact symAct_mono (ha.posSemidef.mul_mul_conjTranspose_same U) h n

end CongruentForms
#print axioms CongruentForms.symAct_posDef
#print axioms CongruentForms.symPacket
#print axioms CongruentForms.symAct_smul
#print axioms CongruentForms.symAct_mono
#print axioms CongruentForms.symAct_order
