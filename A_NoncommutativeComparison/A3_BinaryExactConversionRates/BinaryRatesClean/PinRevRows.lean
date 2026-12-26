import PinRevContract
import FormUnitary

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

abbrev Active (w : L → ℝ) := {i : L // 0 < w i}

def restored (A B : Sq D) := CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹)

theorem restored_pos {A B : Sq D} (ha : A.PosDef) (hb : B.PosDef) :
    (restored A B).PosDef := form_sqrt_pos (surround (form_sqrt_pos ha).inv hb)

def rows (w : L → ℝ) (X : Option (Active w) → Sq D) : Option L → Sq D
  | none => X none
  | some i => if h : 0 < w i then restored (X none) (X (some ⟨i,h⟩)) else 1

variable {X Y : Option (Active w) → Sq D}

theorem rows_pos (hx : ∀ i, (X i).PosDef) : ∀ i, (rows w X i).PosDef := by
  rintro (_|i)
  · exact hx none
  rw [rows]
  split
  · exact restored_pos (hx _) (hx _)
  exact Matrix.PosDef.one

theorem row_some (i : L) (hi : 0 < w i) :
    rows w X (some i) = restored (X none) (X (some ⟨i,hi⟩)) := by
  rw [rows,dite_eq_left hi]

def restore (w : L → ℝ) (P : Packet (Option (Active w))) : Packet (Option L) where
  D := P.D
  val := rows w P.val
  hp := rows_pos P.hp

theorem restore_sum (P Q : Packet (Option (Active w))) :
    restore w (P.sum Q) = (restore w P).sum (restore w Q) := by
  unfold restore Packet.sum
  congr 1
  change rows w (fun i => blk (P.val i) (Q.val i)) = fun i => blk (rows w P.val i) (rows w Q.val i)
  funext i
  cases i with
  | none => rfl
  | some j =>
    by_cases h : 0 < w j
    · rw [row_some j h,row_some j h,row_some j h]
      let t : Option (Active w) := some ⟨j,h⟩
      simp only [restored,form_sqrt_sum (P.hp none) (Q.hp none),
        form_inv_sum (form_sqrt_pos (P.hp none)) (form_sqrt_pos (Q.hp none)),blk_mul]
      exact form_sqrt_sum (surround (form_sqrt_pos (P.hp none)).inv (P.hp t))
        (surround (form_sqrt_pos (Q.hp none)).inv (Q.hp t))
    simp only [rows,dite_eq_right h]
    exact fromBlocks_one.symm

theorem restore_prod (P Q : Packet (Option (Active w))) :
    restore w (P.prod Q) = (restore w P).prod (restore w Q) := by
  unfold restore Packet.prod
  congr 1
  change rows w (fun i => P.val i ⊗ₖ Q.val i) = fun i => rows w P.val i ⊗ₖ rows w Q.val i
  funext i
  cases i with
  | none => rfl
  | some j =>
    by_cases h : 0 < w j
    · rw [row_some j h,row_some j h,row_some j h]
      let t : Option (Active w) := some ⟨j,h⟩
      simp only [restored,form_sqrt_prod (P.hp none) (Q.hp none),
        form_inv_prod (form_sqrt_pos (P.hp none)) (form_sqrt_pos (Q.hp none)),← mul_kronecker_mul]
      exact form_sqrt_prod (surround (form_sqrt_pos (P.hp none)).inv (P.hp t))
        (surround (form_sqrt_pos (Q.hp none)).inv (Q.hp t))
    simp only [rows,dite_eq_right h]
    exact one_kronecker_one.symm

theorem restore_unitary (P Q : Packet (Option (Active w))) (U : Matrix Q.D P.D ℂ)
    (hu : Uᴴ*U = 1) (hv : U*Uᴴ = 1) (e : ∀ i, U * P.val i = Q.val i * U) :
    ∀ i, U * rows w P.val i = rows w Q.val i * U := by
  rintro (_|j)
  · exact e none
  by_cases h : 0 < w j
  · rw [row_some j h,row_some j h]
    let t : Option (Active w) := some ⟨j,h⟩
    have d := form_inv_unitary (form_sqrt_pos (P.hp none)) (form_sqrt_pos (Q.hp none))
      (form_sqrt_unitary (P.hp none) (Q.hp none) hu hv (e none))
    apply form_sqrt_unitary (surround (form_sqrt_pos (P.hp none)).inv (P.hp t))
      (surround (form_sqrt_pos (Q.hp none)).inv (Q.hp t)) hu hv
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,d,Matrix.mul_assoc _ U,e t,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ U,d,← Matrix.mul_assoc]
  simp only [rows,dite_eq_right h,Matrix.mul_one,Matrix.one_mul]

end PinRev
#print axioms PinRev.Active
#print axioms PinRev.restored
#print axioms PinRev.restored_pos
#print axioms PinRev.rows
#print axioms PinRev.rows_pos
#print axioms PinRev.row_some
#print axioms PinRev.restore
#print axioms PinRev.restore_sum
#print axioms PinRev.restore_prod
#print axioms PinRev.restore_unitary