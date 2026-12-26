import ScalarPacket
import PacketRing

noncomputable section
namespace JointGrid
open scoped NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ}

def packetScalar (hw : OpenPowers w) (hs : SumLaw w) (hf : FlagLaw w) :
    let _ := packetRing hw hs
    ℝ≥0 →+* Space w := by
  let _ := packetRing hw hs
  exact {
    toFun := fun c => tag w (scalarPacket w c)
    map_one' := congrArg (tag w) (scalar_packet_one w)
    map_zero' := congrArg (tag w) (scalar_packet_zero w)
    map_add' := fun a b => tag_eq.mpr (scalar_packet_add hw hf a b)
    map_mul' := fun a b => tag_eq.mpr (scalar_packet_mul hw a b) }

@[instance_reducible]
def packetAlg (hw : OpenPowers w) (hs : SumLaw w) (hf : FlagLaw w) :
    let _ := packetRing hw hs
    Algebra ℝ≥0 (Space w) := by
  let _ := packetRing hw hs
  exact (packetScalar hw hs hf).toAlgebra

theorem smul_tag (hw : OpenPowers w) (hs : SumLaw w) (hf : FlagLaw w) :
    let _ := packetRing hw hs
    let _ := packetAlg hw hs hf
    ∀ {c : ℝ≥0}, 0 < c → ∀ X : Packet L, c • tag w X = tag w (Packet.scale w c X) := by
  intro inst alg c hc X
  exact tag_eq.mpr (scalar_packet_act hw hc X)

theorem smul_unit (hw : OpenPowers w) (hs : SumLaw w) (hf : FlagLaw w) :
    let _ := packetRing hw hs
    let _ := packetAlg hw hs hf
    ∀ {c : ℝ≥0}, 0 < c → c • (1:Space w) = tag w (unitPacket w c) := by
  intro inst alg c hc
  rw [Algebra.smul_def,mul_one]
  exact congrArg (tag w) (scalar_packet_val w hc)

end JointGrid
#print axioms JointGrid.packetScalar
#print axioms JointGrid.packetAlg
#print axioms JointGrid.smul_tag
#print axioms JointGrid.smul_unit
