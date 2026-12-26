import PinnedRing
import PinnedBound
import ReadExists
import ReadScale

noncomputable section
namespace PinnedRates
open Matrix QuantumCommon QCert BlockDiagMemory RegularBridge WindowBridge Real
open JointGrid (Packet Full OpenPowers)
open scoped MatrixOrder ComplexOrder Kronecker NNReal
set_option maxHeartbeats 1800000

variable {L : Type} {w : L → ℝ}

def weakPacket (X : Packet (Option L)) : Packet L where
  D := X.D
  val i := X.val (some i)
  hp i := X.hp (some i)

theorem weak_forget {X Y : Packet (Option L)} (p : Pins w X Y) :
    JointGrid.Across w (weakPacket X).val (weakPacket Y).val := by
  obtain ⟨Φ,_,h⟩ := p
  exact ⟨Φ,h⟩

theorem weak_trace [Finite L] (hw : OpenPowers w) (wp : ∃ i, 0 < w i) :
    let _ := packetRing hw
    ∃ g : Space w →+ ℝ, (∀ x y, Below w x y → g x ≤ g y) ∧
      g 1 < g (tag w (shiftPacket w 1)) := by
  intro inst
  obtain ⟨f,r⟩ := JointGrid.reading_exists hw wp
  let h : Space w → ℝ := Quotient.lift (s:=packetSetoid w) (fun X => f (weakPacket X)) (by
    intro X Y a
    change PairEq w X Y at a
    exact r.equal ⟨weak_forget a.1,weak_forget a.2⟩)
  let g : Space w →+ ℝ := {
    toFun := h
    map_zero' := JointGrid.read_zero hw r
    map_add' := by
      intro a b
      obtain ⟨X,rfl⟩ := tag_surj w a
      obtain ⟨Y,rfl⟩ := tag_surj w b
      exact r.add (weakPacket X) (weakPacket Y) }
  refine ⟨g,?_,?_⟩
  · intro a b
    obtain ⟨X,rfl⟩ := tag_surj w a
    obtain ⟨Y,rfl⟩ := tag_surj w b
    exact fun p => r.mono (weak_forget (below_tag.mp p))
  · change f (Packet.one L) < f (weakPacket (shiftPacket w 1))
    let c : ℝ≥0 := ⟨exp 1,(exp_pos _).le⟩
    have hc : 0 < c := exp_pos 1
    have eq : weakPacket (shiftPacket w 1) = JointGrid.scalarPacket w c := by
      rw [JointGrid.scalar_packet_val w hc]
      change weakPacket (shiftPacket w 1) = JointGrid.unitPacket w (exp 1)
      have e : JointGrid.unitFactor w (exp 1) = fun i => exp (-w i * 1 / 2) • (1:Sq Unit) := by
        funext i
        rw [JointGrid.unitFactor,log_exp]
      simp only [weakPacket,shiftPacket,JointGrid.unitPacket,e]
    rw [eq,r.one,JointGrid.read_scalar hw r]
    exact one_lt_exp_iff.mpr one_pos

end PinnedRates
#print axioms PinnedRates.weakPacket
#print axioms PinnedRates.weak_forget
#print axioms PinnedRates.weak_trace

