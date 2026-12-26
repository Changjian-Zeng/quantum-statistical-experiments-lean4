import UnitOrder
import PacketRead
import PacketAlgebra
import PacketRelation
import AuxiliaryOrder
import LiftLaws
noncomputable section
namespace JointGrid
open RegularBridge
open WindowBridge
open Matrix QuantumCommon QCert BlockDiagMemory Real ConsumerShift ConsumerResolvent ConsumerColumn
open scoped MatrixOrder ComplexOrder Kronecker
set_option maxHeartbeats 3000000

open scoped NNReal
variable {L : Type} {w : L → ℝ}

theorem ordered_packets [Finite L] (hw : OpenPowers w) (wp : ∃ i, 0 < w i)
    (hs : SumLaw w) (hf : FlagLaw w) :
    let _ := packetRing hw hs
    let _ := packetAlg hw hs hf
    Compatible (Below w) := by
  intro inst alg
  obtain ⟨re,trans,add,mul,zero⟩ := order_rules hw hs
  have up (x : Space w) : ∃ t : ℝ≥0, 0 < t ∧ Below w x (t • (1:Space w)) := by
    obtain ⟨X,rfl⟩ := tag_surj w x
    obtain ⟨c,hc,p⟩ := packet_upper hw X
    refine ⟨c,hc,?_⟩
    rw [smul_unit hw hs hf hc]
    exact below_tag.mpr p
  have sc {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
      (z : Below w (a • (1:Space w)) (b • (1:Space w))) : a ≤ b := by
    rw [smul_unit hw hs hf ha,smul_unit hw hs hf hb] at z
    obtain ⟨i,p⟩ := wp
    exact unit_le (a := (a:ℝ)) (b := (b:ℝ)) ha hb ⟨i,p,(hw i).2.1⟩ (below_tag.mp z)
  refine ⟨re,trans,add,mul,zero,unit_finite re trans add zero up sc,?_,?_⟩
  · intro x
    obtain ⟨c,_,p⟩ := up x
    exact ⟨c,p⟩
  · intro x hx
    obtain ⟨X,rfl⟩ := tag_surj w x
    have nx : Nonempty X.D := tag_nonempty hw hs hx
    obtain ⟨t,ht,p⟩ := packet_lower hw X
    refine ⟨t,?_⟩
    rw [smul_tag hw hs hf ht]
    exact (below_tag (w := w) (X := Packet.one L) (Y := Packet.scale w t X)).mpr p

theorem lift_read {X Y : Packet L} (hw : OpenPowers w) (hs : SumLaw w)
    (h : AllReadings w X Y) :
    let _ := packetRing hw hs
    Comparable (Below w) (tag w X) (tag w Y) := by
  intro inst f hf
  have read : Reading w (fun T => f (tag w T)) :=
    ⟨map_one f,fun U V => map_add f (tag w U) (tag w V),
      fun U V => map_mul f (tag w U) (tag w V),fun a => hf _ _ (below_tag.mpr a)⟩
  exact h _ read

theorem auxiliary_of_readings [Finite L] {X Y : Packet L} [Nonempty Y.D]
    (hw : OpenPowers w) (wp : ∃ i, 0 < w i) (h : AllReadings w X Y)
    {t : ℝ} (ht : 0 < t) : SingleAux X.val Y.val w t := by
  let hs : SumLaw w := sum_law hw
  let hf : FlagLaw w := flag_law hw
  let _ := packetRing hw hs
  let _ := packetAlg hw hs hf
  have comp := ordered_packets hw wp hs hf
  have hy : tag w Y ≠ 0 := tag_nonzero hw hs
  let b : ℝ≥0 := ⟨exp t,(exp_pos t).le⟩
  have hb : 1 < b := one_lt_exp_iff.mpr ht
  obtain ⟨z,nz,step⟩ := auxiliary_order comp hy (lift_read hw hs h) hb
  obtain ⟨Z,rfl⟩ := tag_surj w z
  have nz' : Nonempty Z.D := tag_nonempty hw hs nz
  change Below w (tag w (X.prod Z)) (b • tag w (Y.prod Z)) at step
  rw [smul_tag hw hs hf (zero_lt_one.trans hb)] at step
  have a := below_tag.mp step
  have eq : (Packet.scale w b (Y.prod Z)).val =
      (fun i => exp (-w i*t/2) • (Y.prod Z).val i) := by
    change (fun i => exp (-w i*log (exp t)/2) • (Y.prod Z).val i) = _
    rw [log_exp]
  rw [eq] at a
  exact aux_from_packet (Z := Z) hw a

end JointGrid
#print axioms JointGrid.ordered_packets
#print axioms JointGrid.lift_read
#print axioms JointGrid.auxiliary_of_readings
