import PinnedRingScale
import PinnedFlag

noncomputable section
namespace PinnedRates
open JointGrid (Packet OpenPowers)
open scoped NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ}

theorem scalar_packet_add (hw : OpenPowers w) (a b : ℝ≥0) :
    PairEq w (scalarPacket w (a + b)) ((scalarPacket w a).sum (scalarPacket w b)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_add, scalar_packet_zero]
    have c := packet_add_comm hw (Packet.zero (Option L)) (scalarPacket w b)
    have z := packet_add_zero hw (scalarPacket w b)
    exact ⟨z.2.trans c.2, c.1.trans z.1⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rw [add_zero, scalar_packet_zero]
    have z := packet_add_zero hw (scalarPacket w a)
    exact ⟨z.2, z.1⟩
  have pa : 0 < a := pos_iff_ne_zero.mpr ha
  have pb : 0 < b := pos_iff_ne_zero.mpr hb
  rw [scalar_packet_val w pa, scalar_packet_val w pb, scalar_packet_val w (add_pos pa pb)]
  have h := scalar_pos_add hw (NNReal.coe_pos.mpr pa) (NNReal.coe_pos.mpr pb)
  exact ⟨h.2, h.1⟩

def packetScalar (hw : OpenPowers w) :
    let _ := packetRing hw
    ℝ≥0 →+* Space w := by
  let _ := packetRing hw
  exact {
    toFun := fun c => tag w (scalarPacket w c)
    map_one' := tag_eq.mpr (scalar_packet_one hw)
    map_zero' := congrArg (tag w) (scalar_packet_zero w)
    map_add' := fun a b => tag_eq.mpr (scalar_packet_add hw a b)
    map_mul' := fun a b => tag_eq.mpr (scalar_packet_mul hw a b) }

@[instance_reducible]
def packetAlgebra (hw : OpenPowers w) :
    let _ := packetRing hw
    Algebra ℝ≥0 (Space w) := by
  let _ := packetRing hw
  exact (packetScalar hw).toAlgebra

theorem smul_tag (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ {c : ℝ≥0} (hc : 0 < c) (X : Packet (Option L)), c • tag w X = tag w (scale w hc X) := by
  intro inst alg c hc X
  exact tag_eq.mpr (scalar_packet_act hw hc X)

theorem smul_unit (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ {c : ℝ≥0} (hc : 0 < c), c • (1 : Space w) = tag w (scalarPos w (NNReal.coe_pos.mpr hc)) := by
  intro inst alg c hc
  rw [Algebra.smul_def, mul_one]
  exact congrArg (tag w) (scalar_packet_val w hc)

theorem below_smul (hw : OpenPowers w) :
    let _ := packetRing hw
    let _ := packetAlgebra hw
    ∀ {x y : Space w}, Below w x y → ∀ c : ℝ≥0, Below w (c • x) (c • y) := by
  intro inst alg x y h c
  rw [Algebra.smul_def, Algebra.smul_def, mul_comm _ x, mul_comm _ y]
  exact (order_rules hw).2.2.2 h _

end PinnedRates

#print axioms PinnedRates.scalar_packet_add
#print axioms PinnedRates.packetScalar
#print axioms PinnedRates.packetAlgebra
#print axioms PinnedRates.smul_tag
#print axioms PinnedRates.smul_unit
#print axioms PinnedRates.below_smul
