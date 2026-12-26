import PinnedFactor
import PinnedTrace
import PinnedRingMass
import PinnedResetPacket
import PinnedBoundBox
import AnchorResult

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ}
open AnchorRates

def shift (w : L → ℝ) (t : ℝ) : Space w := tag w (shiftPacket w t)

theorem reset_order [Finite L] (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    SourceOrder (Below w) (shift w) := by
  intro inst alg
  obtain ⟨refl,trans,add,mul⟩ := order_rules hw
  have z : shift w 0 = 1 := tag_eq.mpr (shift_zero hw)
  refine ⟨refl,trans,add,below_smul hw,mul,z,fun a b => tag_eq.mpr (shift_add hw a b),
    fun h => below_tag.mpr (shift_mono hw h),?_⟩
  intro k r _ hr
  apply reset_reserve (fun i => (1 - w i)⁻¹) z _ k r hr
  intro a b t _ c hc p
  change Below w (tag w (shiftPacket w a) + c • tag w (Packet.one (Option L)))
    (tag w (shiftPacket w b) + c • tag w (shiftPacket w t))
  rw [smul_tag hw hc,smul_tag hw hc]
  exact below_tag.mpr (pin_reset hw hc (fun i =>
    reset_by_test (NNReal.coe_pos.mpr hc) (hw i).2.1 (p i)))

theorem pin_system [Finite L] (hw : OpenPowers w) (wp : ∃ i, 0 < w i) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    AnchorSystem (μ hw) (Below w) (shift w) := by
  intro inst alg
  refine ⟨reset_order hw,μ_scale hw,?_,μ_eq hw,fun _ => μ_pos hw,?_,weak_trace hw wp⟩
  · intro t
    rw [shift,μ_tag]
    change (1 : Sq Unit).trace.re = 1
    simp
  · intro x
    obtain ⟨X,rfl⟩ := tag_surj w x
    intro h
    rw [μ_tag] at h
    obtain ⟨a,b,p,q⟩ := pinned_box_re hw X h
    exact ⟨a,b,below_tag.mpr p,below_tag.mpr q⟩

def pinSlopes (hw : OpenPowers w) (X Y : Packet (Option L)) : Set ℝ :=
  let _ := packetRing hw
  let _ := packetAlgebra hw
  sourceSlopes (μ hw) (Below w) (shift w) (tag w X) (tag w Y)

theorem pin_max [Finite L] (hw : OpenPowers w) (wp : ∃ i, 0 < w i)
    {X Y : Packet (Option L)} (hx : (X.val none).trace.re = 1)
    (hy : (Y.val none).trace.re = 1) :
    let _ := packetRing hw
    ∃ r, IsGreatest (pinSlopes hw X Y) r ∧
      IsGLB (sourceAux (Below w) (shift w) (tag w X) (tag w Y)) r := by
  intro inst
  let _ := packetAlgebra hw
  exact source_max (pin_system hw wp) (x:=tag w X) (y:=tag w Y) hx hy

end PinnedRates
#print axioms PinnedRates.shift
#print axioms PinnedRates.reset_order
#print axioms PinnedRates.pin_system
#print axioms PinnedRates.pinSlopes
#print axioms PinnedRates.pin_max

