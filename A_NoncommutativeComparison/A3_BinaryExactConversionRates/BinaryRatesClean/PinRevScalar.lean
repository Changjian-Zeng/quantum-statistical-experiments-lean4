import PinRevOrder
import AnchorCharacterShift
import AnchorPacket
import MinusScalar

noncomputable section
namespace PinRev
open Matrix QuantumCommon QCert BlockDiagMemory Real RegularBridge WindowBridge
open JointGrid JointLift SingleSign CongruentForms
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1500000
variable {L D : Type} [Fintype D] [DecidableEq D] {w : L → ℝ}

open ArcOrder (anchorWeight)
open PinnedRates (scale)
variable {f : Packet (Option L) → ℝ}

def evaluate (w : L → ℝ) (f : Packet (Option L) → ℝ) (X : Packet (Option (Active w))) :=
  f (restore w X)

theorem evaluate_unitary (hw : OpenPowers w) (r : Reverse w f)
    (P Q : Packet (Option (Active w))) (U : Matrix Q.D P.D ℂ)
    (hu : Uᴴ*U = 1) (hv : U*Uᴴ = 1) (e : ∀ i, U * P.val i = Q.val i * U) :
    evaluate w f P = evaluate w f Q :=
  eval_unitary hw r (restore w P) (restore w Q) U hu hv (restore_unitary P Q U hu hv e)

theorem scalar_product (hw : OpenPowers w) (r : Reverse w f)
    (y z : Option (Active w) → ℝ) :
    evaluate w f (scalarInput (y + z)) =
      evaluate w f (scalarInput y) * evaluate w f (scalarInput z) := by
  let U : Matrix Unit (Unit × Unit) ℂ := Matrix.of fun _ _ => 1
  have iso : Uᴴ * U = 1 := by
    ext i j : 1
    obtain ⟨⟨⟩,⟨⟩⟩ := i
    obtain ⟨⟨⟩,⟨⟩⟩ := j
    simp [U,Matrix.mul_apply]
  have co : U * Uᴴ = 1 := by
    ext ⟨⟩ ⟨⟩ : 1
    simp [U,Matrix.mul_apply]
  have p : evaluate w f ((scalarInput y).prod (scalarInput z)) =
      evaluate w f (scalarInput (y + z)) := by
    apply evaluate_unitary hw r _ _ U iso co
    intro i
    change U * ((exp (y i) • (1 : Sq Unit)) ⊗ₖ (exp (z i) • (1 : Sq Unit))) =
      (exp (y i + z i) • (1 : Sq Unit)) * U
    rw [smul_kronecker,kronecker_smul,one_kronecker_one,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,smul_smul,Real.exp_add]
  rw [← p,evaluate,restore_prod,r.prod]
  rfl

theorem scalar_weight (hw : OpenPowers w) (r : Reverse w f) :
    evaluate w f (scalarInput (anchorWeight (fun i : Active w => w i.val))) = exp 1 := by
  let s := anchorWeight (fun i : Active w => w i.val)
  let c : ℝ≥0 := ⟨exp 1,(exp_pos _).le⟩
  have hc : 0 < c := NNReal.coe_pos.mp (exp_pos 1)
  have h : evaluate w f (scalarInput s) = f (scale w hc (Packet.one (Option L))) := by
    apply same_rows hw r (rows_pos (scalarInput s).hp) (scale w hc (Packet.one (Option L))).hp
    · rfl
    intro i hi
    rw [row_some i hi]
    change restored (exp 1 • (1:Sq Unit)) (exp (1-w i) • (1:Sq Unit)) =
      exp (-w i * log (exp 1) / 2) • (1:Sq Unit)
    rw [restored,root_line,inv_line,smul_mul_assoc,Matrix.one_mul,smul_smul,
      smul_mul_assoc,Matrix.one_mul,smul_smul,← exp_add,← exp_add,root_line,log_exp]
    congr 2
    ring
  rw [h,r.scalar hc,r.one,mul_one]
  rfl

variable [Finite L]

theorem scalar_pos (hw : OpenPowers w) (r : Reverse w f)
    (x : Option (Active w) → ℝ) : 0 < evaluate w f (scalarInput x) := by
  let _ : Nonempty (restore w (scalarInput x)).D := inferInstanceAs (Nonempty Unit)
  exact eval_pos hw r _

theorem scalar_mono (hw : OpenPowers w) (r : Reverse w f)
    {x y : Option (Active w) → ℝ} (h : x ≤ y) :
    evaluate w f (scalarInput x) ≤ evaluate w f (scalarInput y) := by
  apply restore_order hw r (scalarInput x).hp (scalarInput y).hp
  intro i
  change exp (x i) • (1:Sq Unit) ≤ exp (y i) • (1:Sq Unit)
  rw [Matrix.le_iff,← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (exp_le_exp.mpr (h i)))

def scalarLog (hw : OpenPowers w) (r : Reverse w f) : (Option (Active w) → ℝ) →+ ℝ where
  toFun := fun x => log (evaluate w f (scalarInput x))
  map_add' := fun x y => by rw [scalar_product hw r,log_mul (scalar_pos hw r x).ne'
    (scalar_pos hw r y).ne']
  map_zero' := by
    have a := scalar_product hw r 0 0
    rw [zero_add] at a
    have b := (mul_right_inj' (scalar_pos hw r 0).ne').mp ((mul_one _).trans a)
    rw [← b,log_one]

end PinRev
#print axioms PinRev.evaluate
#print axioms PinRev.evaluate_unitary
#print axioms PinRev.scalar_product
#print axioms PinRev.scalar_weight
#print axioms PinRev.scalar_pos
#print axioms PinRev.scalar_mono
#print axioms PinRev.scalarLog