import PinnedCompare

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge JointGrid Real Filter
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1600000

variable {L : Type} {w : L → ℝ}

def shiftPacket (w : L → ℝ) (t : ℝ) : Packet (Option L) where
  D := Unit
  val i := match i with
    | none => 1
    | some j => exp (-w j * t / 2) • (1:Sq Unit)
  hp i := by
    cases i with
    | none => exact Matrix.PosDef.one
    | some j => exact Matrix.PosDef.one.smul (exp_pos _)

theorem shift_none (w : L → ℝ) (t : ℝ) :
    (shiftPacket w t).val none = (1:Sq Unit) := rfl

theorem shift_some (w : L → ℝ) (t : ℝ) (i : L) :
    (shiftPacket w t).val (some i) = exp (-w i * t / 2) • (1:Sq Unit) := rfl

theorem shift_zero (hw : OpenPowers w) : PairEq w (shiftPacket w 0) (Packet.one (Option L)) := by
  apply pair_move hw (Equiv.refl Unit)
  rintro (_|i)
  · rfl
  · change (1:Sq Unit) = exp (-w i * 0 / 2) • (1:Sq Unit)
    rw [mul_zero,zero_div,exp_zero,one_smul]

theorem shift_add (hw : OpenPowers w) (a b : ℝ) :
    PairEq w (shiftPacket w (a+b)) ((shiftPacket w a).prod (shiftPacket w b)) := by
  apply pair_move hw (Equiv.prodPUnit Unit).symm
  rintro (_|i)
  · ext ⟨⟩ ⟨⟩ : 1
    change (1:Sq Unit) () () * (1:Sq Unit) () () = (1:Sq Unit) () ()
    rw [Matrix.one_apply_eq,one_mul]
  · ext ⟨⟩ ⟨⟩ : 1
    change (exp (-w i * a / 2) • (1:Sq Unit)) () () *
      (exp (-w i * b / 2) • (1:Sq Unit)) () () =
      (exp (-w i * (a+b) / 2) • (1:Sq Unit)) () ()
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul,mul_one,
      ← Complex.ofReal_mul,← exp_add]
    rw [show -w i * a / 2 + -w i * b / 2 = -w i * (a+b) / 2 by ring]

theorem shift_mono (hw : OpenPowers w) {a b : ℝ} (le : a ≤ b) :
    Pins w (shiftPacket w a) (shiftPacket w b) := by
  refine ⟨CPTPMap.id Unit,CPTPMap.id_apply _,fun i => ?_⟩
  let X := exp (-w i * a / 2) • (1:Sq Unit)
  have h := (full_scale (hw i).2.1).mpr ((full_self X (w i)).mono (sub_nonneg.mpr le))
  unfold X at h
  rw [smul_smul,← exp_add,show -w i * (b-a) / 2 + -w i * a / 2 = -w i * b / 2 by ring] at h
  exact h

end PinnedRates
#print axioms PinnedRates.shiftPacket
#print axioms PinnedRates.shift_none
#print axioms PinnedRates.shift_some
#print axioms PinnedRates.shift_zero
#print axioms PinnedRates.shift_add
#print axioms PinnedRates.shift_mono