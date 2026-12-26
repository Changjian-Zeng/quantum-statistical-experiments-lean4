import PinnedBound
import PinnedRingScale
import ReadTensor

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real
open JointGrid (OpenPowers Packet Full full_scale split_tensor splitFirst tensor_zero)
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 1900000

variable {L : Type} {w : L → ℝ}

def shifted (w : L → ℝ) (t : ℝ) (X : Packet (Option L)) : Packet (Option L) where
  D := X.D
  val i := match i with
    | none => X.val none
    | some l => exp (-w l*t/2) • X.val (some l)
  hp i := by
    cases i with
    | none => exact X.hp none
    | some l => exact (X.hp (some l)).smul (exp_pos _)

theorem shifted_none (w : L → ℝ) (t : ℝ) (X : Packet (Option L)) (n : ℕ) :
    (shifted w t (X.tensor n)).val none = tensorPowerMat (X.val none) n := rfl

theorem shifted_some (w : L → ℝ) (t : ℝ) (X : Packet (Option L)) (n : ℕ) (i : L) :
    (shifted w t (X.tensor n)).val (some i) =
      exp (-w i*t/2) • tensorPowerMat (X.val (some i)) n := rfl

theorem shift_act (hw : OpenPowers w) (X : Packet (Option L)) (t : ℝ) :
    PairEq w ((shiftPacket w t).prod X) (shifted w t X) := by
  apply pair_move hw (Equiv.punitProd X.D)
  rintro (_|i)
  · have h := scalar_action 1 (X.val none)
    rw [one_smul,one_smul] at h
    exact h
  · exact scalar_action (exp (-w i*t/2)) (X.val (some i))

theorem tag_tensor (hw : OpenPowers w) (X : Packet (Option L)) (n : ℕ) :
    let _ := packetRing hw
    tag w X ^ n = tag w (X.tensor n) := by
  intro inst
  induction n with
  | zero =>
    rw [pow_zero]
    let e := Equiv.ofUnique (Fin 0 → X.D) Unit
    have p : PairEq w (X.tensor 0) (Packet.one (Option L)) := by
      apply pair_move hw e
      intro i
      change (1:Sq Unit).submatrix e e = tensorPowerMat (X.val i) 0
      rw [submatrix_one_equiv,tensor_zero]
    exact (tag_eq.mpr p).symm
  | succ n ih =>
    rw [pow_succ',ih]
    have p : PairEq w (X.tensor (n+1)) (X.prod (X.tensor n)) :=
      pair_move hw (splitFirst X.D n) (fun i => (split_tensor (X.val i) n).symm)
    exact (tag_eq.mpr p).symm

theorem shift_tensor (hw : OpenPowers w) (Y : Packet (Option L)) (m : ℕ) (t : ℝ) :
    let _ := packetRing hw
    tag w (shiftPacket w t) * tag w Y ^ m = tag w (shifted w t (Y.tensor m)) := by
  intro inst
  rw [tag_tensor hw Y m]
  exact tag_eq.mpr (shift_act hw (Y.tensor m) t)

theorem below_tensor (hw : OpenPowers w) (X Y : Packet (Option L)) (n m : ℕ) (t : ℝ) :
    let _ := packetRing hw
    Below w (tag w X ^ n) (tag w (shiftPacket w t) * tag w Y ^ m) ↔
      ∃ Φ : CPTPMap (Fin n → X.D) (Fin m → Y.D),
        Φ.apply (tensorPowerMat (X.val none) n) = tensorPowerMat (Y.val none) m ∧
        ∀ i, Full Φ (tensorPowerMat (X.val (some i)) n)
          (tensorPowerMat (Y.val (some i)) m) (w i) t := by
  intro inst
  rw [tag_tensor hw X n,shift_tensor hw Y m t,below_tag]
  constructor
  · rintro ⟨Φ,h,q⟩
    exact ⟨Φ,h,fun i => (full_scale (hw i).2.1).mp (q i)⟩
  · rintro ⟨Φ,h,q⟩
    exact ⟨Φ,h,fun i => (full_scale (hw i).2.1).mpr (q i)⟩

end PinnedRates
#print axioms PinnedRates.shifted
#print axioms PinnedRates.shifted_none
#print axioms PinnedRates.shifted_some
#print axioms PinnedRates.shift_act
#print axioms PinnedRates.tag_tensor
#print axioms PinnedRates.shift_tensor
#print axioms PinnedRates.below_tensor