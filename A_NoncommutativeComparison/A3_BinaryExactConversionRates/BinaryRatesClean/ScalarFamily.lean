import PowerReading
import AcrossSum

noncomputable section
namespace SingleSign
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge JointGrid WindowBridge Filter JointLift
open scoped MatrixOrder ComplexOrder Kronecker Topology
set_option maxHeartbeats 1600000

variable {I D F O : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] [Fintype O] [DecidableEq O]

variable {L : Type} {w : L → ℝ} {f : Packet L → ℝ}

open scoped NNReal

def shiftBy (w x : L → ℝ) (X : Packet L) : Packet L where
  D := X.D
  val := fun i => exp (-w i * x i / 2) • X.val i
  hp := fun i => (X.hp i).smul (exp_pos _)

def lineTest (w x : L → ℝ) : Packet L := shiftBy w x (Packet.one L)

theorem line_val (w x : L → ℝ) (i : L) :
    (lineTest w x).val i = exp (-w i * x i / 2) • (1:Sq Unit) := rfl

theorem shift_act (hw : OpenPowers w) (x : L → ℝ) (X : Packet L) :
    Equivalent w ((lineTest w x).prod X) (shiftBy w x X) := by
  apply equiv_move hw (Equiv.punitProd X.D)
  intro i
  change (exp (-w i * x i / 2) • X.val i).submatrix
    (Equiv.punitProd X.D) (Equiv.punitProd X.D) =
      (exp (-w i * x i / 2) • (1:Sq Unit)) ⊗ₖ X.val i
  rw [smul_kronecker]
  ext ⟨u,a⟩ ⟨v,b⟩ : 1
  rw [submatrix_apply,Matrix.smul_apply,Matrix.smul_apply,kronecker_apply,
    Subsingleton.elim u v,Matrix.one_apply_eq,one_mul]
  rfl

theorem shift_read (hw : OpenPowers w) (r : Reading w f) (x : L → ℝ) (X : Packet L) :
    f (shiftBy w x X) = f (lineTest w x) * f X := by
  rw [← r.equal (shift_act hw x X),r.mul]

theorem line_add (hw : OpenPowers w) (r : Reading w f) (x y : L → ℝ) :
    f (lineTest w (x+y)) = f (lineTest w x) * f (lineTest w y) := by
  rw [← shift_read hw r]
  apply r.equal
  apply equiv_move hw (Equiv.refl Unit)
  intro i
  change exp (-w i*x i/2) • (exp (-w i*y i/2) • (1:Sq Unit)) =
    exp (-w i*(x i+y i)/2) • (1:Sq Unit)
  rw [smul_smul,← exp_add,mul_add,add_div]

theorem line_const (hw : OpenPowers w) (r : Reading w f) (c : ℝ) :
    f (lineTest w (fun _ => c)) = exp c := by
  let a : ℝ≥0 := ⟨exp c,(exp_pos c).le⟩
  have h : 0 < a := exp_pos c
  have e := read_scalar hw r a
  rw [scalar_packet_val w h] at e
  refine Eq.trans ?_ e
  apply r.equal
  apply equiv_move hw (Equiv.refl Unit)
  intro i
  change exp (-w i * log (exp c)/2) • (1:Sq Unit) = exp (-w i*c/2) • (1:Sq Unit)
  rw [log_exp]

theorem line_mono (hw : OpenPowers w) (r : Reading w f) {x y : L → ℝ} (le : x ≤ y) :
    f (lineTest w x) ≤ f (lineTest w y) := by
  apply r.mono
  refine ⟨CPTPMap.id Unit,fun i => ?_⟩
  have h := (full_self (exp (-w i*x i/2) • (1:Sq Unit)) (w i)).mono (sub_nonneg.mpr (le i))
  have t := (full_scale (hw i).2.1).mpr h
  rw [smul_smul,← exp_add,show -w i*(y i-x i)/2 + -w i*x i/2 = -w i*y i/2 by ring] at t
  exact t

theorem line_pos [Finite L] (hw : OpenPowers w) (r : Reading w f) (x : L → ℝ) :
    0 < f (lineTest w x) := by
  let _ : Nonempty (lineTest w x).D := ⟨()⟩
  exact read_pos hw r _

end SingleSign
#print axioms SingleSign.shiftBy
#print axioms SingleSign.lineTest
#print axioms SingleSign.line_val
#print axioms SingleSign.shift_act
#print axioms SingleSign.shift_read
#print axioms SingleSign.line_add
#print axioms SingleSign.line_const
#print axioms SingleSign.line_mono
#print axioms SingleSign.line_pos
