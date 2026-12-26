import FormBase

noncomputable section
namespace CongruentForms
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge JointGrid WindowBridge
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 400000

variable {L D : Type} [Fintype D] [DecidableEq D] {A : Sq D}

theorem plus_gram_pos (h : A.PosDef) : (Aᴴ*A).PosDef :=
  (Matrix.posSemidef_conjTranspose_mul_self A).posDef_iff_isUnit.mpr (by
    rw [h.isHermitian.eq]
    exact h.isUnit.mul h.isUnit)

theorem plus_inv_inv (h : A.PosDef) : (A⁻¹)⁻¹ = A := by
  apply Matrix.inv_eq_right_inv
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)

def plusFactors (X : Packet L) : Packet L where
  D := X.D
  val := fun i => CFC.sqrt (X.val i)⁻¹
  hp := fun i => form_sqrt_pos (X.hp i).inv

def plusInput (A : Packet L) : Packet L where
  D := A.D
  val := fun i => ((A.val i)ᴴ * A.val i)⁻¹
  hp := fun i => (plus_gram_pos (A.hp i)).inv

theorem plus_recover (A : Packet L) : plusFactors (plusInput A) = A := by
  cases A with
  | mk D X h =>
    unfold plusFactors plusInput
    congr 1
    funext i
    change CFC.sqrt (((X i)ᴴ * X i)⁻¹)⁻¹ = X i
    rw [plus_inv_inv (plus_gram_pos (h i)),(h i).isHermitian.eq,← sq,
      CFC.sqrt_sq _ (h i).posSemidef.nonneg]

theorem plus_input_recover (X : Packet L) : plusInput (plusFactors X) = X := by
  cases X with
  | mk D A h =>
    unfold plusInput plusFactors
    congr 1
    funext i
    change ((CFC.sqrt (A i)⁻¹)ᴴ * CFC.sqrt (A i)⁻¹)⁻¹ = A i
    rw [form_root_gram (h i).inv,plus_inv_inv (h i)]

end CongruentForms
#print axioms CongruentForms.plus_gram_pos
#print axioms CongruentForms.plus_inv_inv
#print axioms CongruentForms.plusFactors
#print axioms CongruentForms.plusInput
#print axioms CongruentForms.plus_recover
#print axioms CongruentForms.plus_input_recover
