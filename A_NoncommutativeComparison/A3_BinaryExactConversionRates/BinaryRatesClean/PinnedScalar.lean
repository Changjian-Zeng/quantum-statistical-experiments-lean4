import PacketLaws
import UnitScalar

noncomputable section
namespace PinnedRates
open JointGrid (Packet unitFactor)
open Matrix QuantumCommon QCert BlockDiagMemory Real
open scoped MatrixOrder ComplexOrder Kronecker NNReal

variable {L : Type}

def scalarPos (w : L → ℝ) {a : ℝ} (ha : 0 < a) : Packet (Option L) where
  D := Unit
  val i := match i with
    | none => a • (1 : Sq Unit)
    | some l => unitFactor w a l
  hp i := by
    cases i with
    | none => exact Matrix.PosDef.one.smul ha
    | some l => exact Matrix.PosDef.one.smul (exp_pos _)

def scalarPacket (w : L → ℝ) (c : ℝ≥0) : Packet (Option L) :=
  if h : 0 < c then scalarPos w (NNReal.coe_pos.mpr h) else Packet.zero (Option L)

def scale (w : L → ℝ) {c : ℝ≥0} (hc : 0 < c) (X : Packet (Option L)) :
    Packet (Option L) where
  D := X.D
  val i := match i with
    | none => (c : ℝ) • X.val none
    | some l => exp (-w l * log c / 2) • X.val (some l)
  hp i := by
    cases i with
    | none => exact (X.hp none).smul (NNReal.coe_pos.mpr hc)
    | some l => exact (X.hp (some l)).smul (exp_pos _)

theorem scalar_packet_val (w : L → ℝ) {c : ℝ≥0} (hc : 0 < c) :
    scalarPacket w c = scalarPos w (NNReal.coe_pos.mpr hc) := dite_eq_left hc

theorem scalar_packet_zero (w : L → ℝ) : scalarPacket w 0 = Packet.zero (Option L) :=
  dite_eq_right (lt_irrefl _)

end PinnedRates

#print axioms PinnedRates.scalarPos
#print axioms PinnedRates.scalarPacket
#print axioms PinnedRates.scale
#print axioms PinnedRates.scalar_packet_val
#print axioms PinnedRates.scalar_packet_zero
